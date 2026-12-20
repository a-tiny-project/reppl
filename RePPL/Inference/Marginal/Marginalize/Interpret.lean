module
public import RePPL.Api
public import RePPL.Meta.ShowOption
public import RePPL.Inference.Core.Reading
public meta import RePPL.Meta.ShowOption
public meta import RePPL.Inference.Core.Reading
public meta import RePPL.Inference.Marginal.Frame.Front
public meta import RePPL.Inference.Marginal.Frame.ForceAt
public meta import RePPL.Inference.Marginal.Frame.Tactic
meta import RePPL.Inference.Marginal.Frame.Plain
public meta import RePPL.Meta.Kernel
public import RePPL.Inference.Core.Tactic.Options
public meta import RePPL.Inference.Core.Tactic.Options
public import RePPL.Inference.Core.Tactic.Account
public meta import RePPL.Inference.Core.Tactic.Account
public import RePPL.Ch.Surface.Sites
public meta import RePPL.Ch.Surface.Sites
import RePPL.Inference.Marginal.Frame.Tactic
import RePPL.Inference.Marginal.Frame.Front
import RePPL.Inference.Marginal.Frame.ForceAt

public import RePPL.Inference.Marginal
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Marginal.Network
public import RePPL.Inference.Marginal.Linear.Script
public import RePPL.Inference.Marginal.Marginalize.Linear
public meta import RePPL.Inference.Marginal.Marginalize.Linear
public import RePPL.Inference.Marginal.Frame.Script
public import RePPL.Inference.Marginal.Frame.Extend.Script
public import RePPL.Inference.Marginal.Frame.Exchange
public import RePPL.Inference.Marginal.Frame.Return
public import RePPL.Inference.Marginal.Frame.Point
public import RePPL.Inference.Marginal.Frame.Unread
public import RePPL.Inference.Marginal.Frame.State
public import RePPL.Inference.Marginal.Frame.Table
public import RePPL.Inference.Marginal.Frame.TableForce
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Grow
public import RePPL.Distributions.Prelude.Normal
public import RePPL.Inference.Marginal.Network.Fit
public import RePPL.Inference.Marginal.Network.Place
public meta import RePPL.Inference.Marginal.Network.Place
public import RePPL.Inference.Marginal.Network.Newest
public import RePPL.Inference.Marginal.Network.Direct
public import RePPL.Inference.Marginal.Marginalize.PlanView
public meta import RePPL.Inference.Marginal.Marginalize.PlanView
public import RePPL.Inference.Marginal.Frame.Join
public import RePPL.Inference.Marginal.Frame.Reading.Drops
public import RePPL.Inference.Marginal.Marginalize.DerivRules
public import RePPL.Ch.Syntax.Binding.Materialize.Cache
public import RePPL.Ch.Surface.Strengthen
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache
public meta import RePPL.Ch.Surface.Strengthen
public meta import RePPL.Inference.Marginal.Frame.Settle
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.AutoDecl
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.AutoDecl
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Tactic.Omega.MinNatAbs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Omega.MinNatAbs
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Eqns
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Eqns
import all Lean.Meta.FunInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.FunInfo
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Match
import all Lean.Meta.PPGoal
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.PPGoal
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
import all Lean.Parser.Tactic.Doc
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Tactic.Doc
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # Interpret: a plan turned into one derivation

A plan says which rule derives each statement; this file applies the rules. It
decides nothing. What it builds is a `Deriv`, the derivation as data: its
soundness is the judgment, and what it draws, and whether that is strict, is
read off it. Each rule is applied at a frame in normal form, with the data
the plan names given to the rule's binders by name, and the frame the rule
states after is put in normal form once, with a proof that it is the stated
frame (`Deriv.exit`), before the next rule sees it. So no rule reduces a frame
an earlier rule left unevaluated, and no step searches for the frame it applies
at. A rule also stands at a place: the path of the statement it derives, the
site of the binder, and the labels of the cells before it, each a literal.

**Normal form.** A frame's structure is evaluated to constructors over literal
contexts, which is the frame by definition. Each phrase it holds is put in the
materialiser's normal form, which is the phrase by a proof the materialiser
returns; the proofs are joined by congruence over the constructors.

**Reading through a frame.** A source phrase is read through a frame by
substituting the frame's reads and materialising; the thinning that erases the
cells then relates the result to a residual phrase, or says the phrase reads a
cell. `translate_of_drops` turns the two certificates into the rule's premise.

**The shape of a derivation.** A statement's rule derives it at the frame
before. A rule that draws, fronts or stores a cell moves the rest of the block
to another frame, so it is applied to the block from that statement on. A block
is its statements in sequence, closed at its last by `Deriv.closeOver` (as
`DerivRules.closeAt` states it). A loop's start and turn are blocks, and the
turn must end at the frame the start left; its cells are then named by the
loop. A branch's arms are blocks, joined over the branch's tag by `Deriv.join`:
a cell's place or a variable's read is one value where neither arm's reads its
arm's result and they are the same, and otherwise the two chosen by the tag.

`Script` is a plan with its cells named by position; `run_plan` runs one
written out, for pins. -/

namespace RePPL.Inference.Marginal.Marginalize.Interpret

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open RePPL.Inference.Marginal.Frame.Close
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Frame.Join
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal.Marginalize.Deriv (Deriv)
open RePPL.Inference.Marginal.Marginalize (CellId)
open RePPL.Ch.Syntax (Site)

variable {Γ Δ L : Ctx} {j : Judgment}

open Lean Meta

/-- The head constructor of a source program, the program unfolded to it, and
the definitions unfolded on the way. -/
meta def sourceForm (source : Expr) : MetaM (String × Expr × List Name) := do
  let (head, body, entered) ← Read.sourceForm source
  return (head, body.consumeMData, entered)

meta partial def varDepth (index : Expr) : MetaM Nat := do
  let index ← whnf index
  if index.isAppOf ``Var.tail then return (← varDepth index.appArg!) + 1 else return 0

open Lean Elab Tactic in
/-- Run `step` on the premise named `tag`, which it must close. -/
meta def onPremise {α : Type} (tag : String) (step : TacticM α) : TacticM α := do
  let goals ← getUnsolvedGoals
  let mut chosen : Option MVarId := none
  for goal in goals do
    if chosen.isNone then
      if let .str _ last := (← goal.getTag).eraseMacroScopes then
        if last == tag then chosen := some goal
  let some goal := chosen | throwError "marginalize: no premise `{tag}`"
  setGoals [goal]
  let result ← step
  let open_ ← getUnsolvedGoals
  unless open_.isEmpty do
    throwError "marginalize: the premise `{tag}` is left open{indentD (goalsToMessageData open_)}"
  setGoals (goals.filter (· != goal))
  return result

/-- The source program of a `Collapsed` goal (`Answer _ collapseRequest source`). -/
meta def collapsedSource? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← instantiateMVars type)
  unless type.isAppOfArity ``RePPL.Inference.Core.Answer 4 do return none
  unless (type.getArg! 2).isAppOf ``RePPL.Inference.Marginal.collapseRequest do return none
  return some type.appArg!

/-- The mark, among a step's options, that a `marginalize` step is running. -/
meta def withinKey : Lean.Name := `reppl.marginalize.within

open Lean Elab Tactic in
/-- Run a `marginalize` step honestly against the declaration's own heartbeat
budget without refunding heartbeats. -/
meta def onOwnAccount {α : Type} (step : TacticM α) : TacticM α := do
  let options ← getOptions
  if options.contains withinKey then
    return ← step
  withTheReader Core.Context
    (fun context => { context with options := context.options.insert withinKey (.ofBool true) })
    step

/-- Whether a type is one of the frame's: syntax, a context, or a frame's own
record of cells and reads. -/
meta def framed (type : Expr) : MetaM Bool := do
  let some head := (← whnfR type).getAppFn.constName? | return false
  return (`RePPL.Ch.Syntax).isPrefixOf head ||
    [``List, ``Option, ``RePPL.Inference.Marginal.Frame.Cell,
      ``RePPL.Inference.Marginal.Frame.Cells, ``RePPL.Inference.Marginal.Frame.Reads,
      ``RePPL.Inference.Marginal.Frame.Frame,
      ``RePPL.Inference.Marginal.Frame.Frame.Reified].contains head

/-- Whether `term` is a substitution or renaming into a family's closed phrase. -/
meta partial def isFamilyCall (term : Expr) : Bool :=
  let term := term.consumeMData
  if (term.isAppOf ``Phrase.subst || term.isAppOf ``Phrase.call || term.isAppOf ``Phrase.rename) &&
      term.getAppNumArgs ≥ 5 then
    let callee := (if term.isAppOf ``Phrase.call then term.getArg! 3 else term.getArg! 2).consumeMData
    let fn := callee.getAppFn
    callee.isAppOf ``CellFamily.move || callee.isAppOf ``CellFamily.weight ||
      callee.isAppOf ``DrawFamily.draw ||
      callee.isAppOf ``RePPL.Inference.Marginal.Frame.Through.movedStatistic ||
      callee.isAppOf ``RePPL.Inference.Marginal.Frame.Through.weightReading ||
      (match fn with
        | .proj ``RePPL.Inference.Marginal.CellFamily _ _ => true
        | .proj ``RePPL.Inference.Marginal.DrawFamily _ _ => true
        | _ => false) ||
      isFamilyCall callee
  else false

/-- A frame computation's value written out by the kernel's reduction. -/
meta partial def written (term : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some known := (← get)[term]? then return known
  let form ← outer
  modify (·.insert term form)
  return form
where
  outer : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
    if isFamilyCall term then return term
    let some reduced ← RePPL.Meta.Kernel.kernelWhnf? term | return term
    let .const head _ := reduced.getAppFn | return term
    unless (← getEnv).isConstructor head do return term
    let arguments ← reduced.getAppArgs.mapM fun argument => do
      if ← framed (← inferType argument) then written argument else pure argument
    return mkAppN reduced.getAppFn arguments

/-- A proof of `test = value` by the kernel's reduction. -/
meta def computedProof? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  let target ← if target.isAppOfArity ``Eq 3 then pure target else whnfR target
  let some (type, test, value) := target.eq? | return none
  if test.hasMVar || type.hasMVar then return none
  if value.hasMVar then
    let normal ← try RePPL.Meta.Kernel.kernelNormal test
      catch error =>
        if error.isInterrupt then throw error
        return none
    unless ← withAssignableSyntheticOpaque (isDefEq value normal) do
      throwError "the value{indentExpr test}\nis{indentExpr normal}\nnot{indentExpr value}"
  else
    match Kernel.isDefEq (← getEnv) (← getLCtx) test value with
    | .ok true => pure ()
    | .ok false => throwError "the two sides are apart{indentExpr target}"
    | .error error =>
        if error matches .interrupted then throwInterruptException
        return none
  let proof := mkApp2 (mkConst ``Eq.refl target.getAppFn.constLevels!) type test
  return some (mkExpectedPropHint proof (← instantiateMVars target))

open Lean Elab Tactic in
elab "computed_rfl" : tactic => do
  let goal ← getMainGoal
  match ← goal.withContext do computedProof? (← goal.getType) with
  | some proof => goal.assign proof; replaceMainGoal []
  | none => evalTactic (← `(tactic| rfl))

open Lean Elab Term in
elab "computed_rfl%" : term <= expected => do
  let target ← instantiateMVars expected
  let target ← if target.isAppOfArity ``Eq 3 then pure target else whnfR target
  if let some (_, test, _) := target.eq? then
    if test.hasMVar then tryPostpone
  match ← computedProof? target with
  | some proof => return proof
  | none => elabTermEnsuringType (← `(rfl)) expected

/-- Answer a `Cells.Through`, `Through.each` or `Through` goal by its shape. -/
meta partial def throughGoal (goal : MVarId) : StateRefT (Std.HashMap Expr Expr) MetaM Bool :=
  goal.withContext do
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let some head := target.getAppFn.constName? | return false
    if head == ``RePPL.Inference.Marginal.Frame.Close.Through then
      let rule ← mkConstWithFreshMVarLevels ``RePPL.Inference.Marginal.Frame.Close.Through.reduce
      let [same] ← (try goal.apply rule catch _ => pure []) | return false
      return ← RePPL.Meta.Kernel.sameByKernel? same
    let rules? :=
      if head == ``RePPL.Inference.Marginal.Frame.Close.Cells.Through then
        some (``RePPL.Inference.Marginal.Frame.Close.Cells.Through.nil,
          ``RePPL.Inference.Marginal.Frame.Close.Cells.Through.cons)
      else if head == ``RePPL.Inference.Marginal.Frame.Close.Through.each then
        some (``RePPL.Inference.Marginal.Frame.Close.Through.each_nil,
          ``RePPL.Inference.Marginal.Frame.Close.Through.each_cons)
      else none
    let some (empty, extended) := rules? | return false
    let arguments := target.getAppArgs
    let size := arguments.size
    unless size ≥ 2 do return false
    let left ← written arguments[size - 2]!
    let right ← written arguments[size - 1]!
    goal.setType (mkAppN target.getAppFn ((arguments.set! (size - 2) left).set! (size - 1) right))
    let ended := match left.getAppFn.constName? with
      | some (.str _ "cons") => false
      | _ => true
    let rule ← mkConstWithFreshMVarLevels (if ended then empty else extended)
    let some premises ← (try some <$> goal.apply rule catch _ => pure none) | return false
    premises.allM throughGoal

syntax "through_value" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| through_value) => do
      let saved ← saveState
      if ← (throughGoal (← getMainGoal)).run' {} then replaceMainGoal []
      else
        saved.restore
        evalTactic (← `(tactic| through_search))

/-- The key evidence of a closed key type. -/
syntax "key_search" : tactic

macro_rules
  | `(tactic| key_search) => `(tactic| first
      | exact RePPL.Inference.Marginal.KeyedTable.Key.unit
      | exact RePPL.Inference.Marginal.KeyedTable.Key.bool
      | exact RePPL.Inference.Marginal.KeyedTable.Key.nat
      | exact RePPL.Inference.Marginal.KeyedTable.Key.index _
      | (refine RePPL.Inference.Marginal.KeyedTable.Key.product ?_ ?_ <;> key_search))

/-- The first-order evidence of a closed type. -/
syntax "evidence_search" : tactic

macro_rules
  | `(tactic| evidence_search) => `(tactic| first
      | exact Ch.Syntax.FirstOrder.unit | exact Ch.Syntax.FirstOrder.bool
      | exact Ch.Syntax.FirstOrder.atom | exact Ch.Syntax.FirstOrder.nat
      | exact Ch.Syntax.FirstOrder.real _ | exact Ch.Syntax.FirstOrder.index _
      | (refine Ch.Syntax.FirstOrder.product ?_ ?_ <;> evidence_search)
      | (refine Ch.Syntax.FirstOrder.sum ?_ ?_ <;> evidence_search)
      | (refine Ch.Syntax.FirstOrder.tensor _ ?_; evidence_search)
      | (refine Ch.Syntax.FirstOrder.memo (by key_search) ?_; evidence_search))

/-- The frame of the main goal's judgment and the size of its source context. -/
meta def goalFrame : Lean.Elab.Tactic.TacticM (Expr × Nat) := do
  let target ← instantiateMVars (← (← Lean.Elab.Tactic.getMainGoal).getType)
  let frame := target.getAppArgs[10]!
  return (frame, (← RePPL.Ch.Surface.Strengthen.contextTypes (← whnfR (← inferType frame)).appArg!).size)

/-- Decode a literal `Nat` expression. -/
meta partial def decodeNat (e : Expr) : MetaM Nat := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return n
  if e.isConstOf ``Nat.zero then return 0
  if e.isAppOfArity ``Nat.succ 1 then return (← decodeNat e.appArg!) + 1
  if let some n ← Meta.getNatValue? e then return n
  throwError "interpret: expected literal Nat{indentExpr e}"

/-- Decode a literal `List Nat` expression. -/
meta partial def decodeNatList (e : Expr) : MetaM (List Nat) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  if e.isAppOfArity ``List.cons 3 then
    return (← decodeNat e.appFn!.appArg!) :: (← decodeNatList e.appArg!)
  throwError "interpret: expected literal List Nat{indentExpr e}"

/-- Decode a literal `Option Nat` expression. -/
meta def decodeOptionNat (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if e.isAppOf ``Option.none then return none
  if e.isAppOfArity ``Option.some 2 then return some (← decodeNat e.appArg!)
  throwError "interpret: expected literal Option Nat{indentExpr e}"

/-- Decode a literal `CellId` expression. -/
meta def decodeCellId (e : Expr) : MetaM CellId := do
  let e ← whnf e
  if e.isAppOfArity ``CellId.mk 2 then
    return { site := ← decodeNatList e.appFn!.appArg!, carried := ← decodeOptionNat e.appArg! }
  throwError "interpret: expected literal CellId{indentExpr e}"

/-- Decode a literal `List CellId` expression. -/
meta partial def decodeCellIds (e : Expr) : MetaM (List CellId) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return []
  if e.isAppOfArity ``List.cons 3 then
    return (← decodeCellId e.appFn!.appArg!) :: (← decodeCellIds e.appArg!)
  throwError "interpret: expected literal List CellId{indentExpr e}"

/-- The types whose terms are a frame's structure. A function that takes one
computes on a frame, and is evaluated; any other is a phrase as written. -/
meta def frameData : List Name :=
  [``Frame, ``Cells, ``Cell, ``RePPL.Inference.Marginal.Frame.Reads, ``Assignment, ``Suffix, ``Var, ``Sigma, ``Prod, ``Option]

/-- The head of a term's type, with reducible names unfolded. -/
meta def typeHead (term : Expr) : MetaM (Option Name × Expr) := do
  let type ← whnfR (← inferType term)
  return (type.getAppFn.constName?, type)

/-- A term that is not a frame's structure, with the frame computations at its
head evaluated. Phrase constructors, substitution, renaming and named programs
stay as written. -/
meta partial def frameHead (term : Expr) : MetaM Expr := do
  let term ← whnfCore term
  let .const name _ := term.getAppFn | return term
  let environment ← getEnv
  if let some (.ctorInfo _) := environment.find? name then return term
  if name == ``Phrase.subst || name == ``Phrase.rename || name == ``Phrase.weaken ||
      name == ``Phrase.instantiate || name == ``Phrase.call then
    return term
  let computes ← term.getAppArgs.anyM fun argument => do
    let (head, _) ← typeHead argument
    return head.any frameData.contains
  unless computes do return term
  let some unfolded ← unfoldDefinition? term | return term
  frameHead unfolded

private meta partial def evaluateData (term : Expr) : MonadCacheT ExprStructEq Expr MetaM Expr :=
  checkCache { val := term : ExprStructEq } fun _ => do
    let (head, type) ← typeHead term
    if type.isSort || (← isProp type) then return term
    let shapes := frameData ++ [``Ty, ``Judgment, ``Grade]
    let structural := match head with
      | some name =>
          shapes.contains name ||
            (name == ``List && (type.appArg!.getAppFn.constName?.any shapes.contains))
      | none => false
    let term ← if structural then whnf term else if type.isForall then pure term else frameHead term
    match term with
    | .lam .. => lambdaTelescope term fun binders body => do mkLambdaFVars binders (← evaluateData body)
    | _ =>
        match term.getAppFn with
        | .const .. | .fvar .. => return mkAppN term.getAppFn (← term.getAppArgs.mapM evaluateData)
        | _ => return term

/-- A frame's data evaluated. Contexts, types, variables, cells, reads and
assignments are evaluated to constructors. A phrase, a family or a literal is
kept as written, with the frame computations inside it evaluated. The result is
the term by definition. -/
meta def evaluated (term : Expr) : MetaM Expr :=
  (evaluateData term).run

/-- Whether a definition is a map and not a program: a function of a phrase, a
variable position or a frame's structure whose result is a phrase, or a function
whose result has the type of one of its own arguments, which is a phrase only
where it is used. The
materialiser computes a map at each variable and never keeps one as a named
program. -/
meta def mapLike (name : Name) : MetaM Bool := do
  if (`RePPL.Ch.Syntax.Binding).isPrefixOf name then return false
  let some (.defnInfo information) := (← getEnv).find? name | return false
  if (← getMatcherInfo? name).isSome then return false
  forallTelescopeReducing information.type fun binders body => do
    let body ← whnfR body
    if body.getAppFn.isFVar then return true
    unless body.isAppOf ``Phrase do return false
    binders.anyM fun binder => do
      let type ← whnfR (← inferType binder)
      return type.getAppFn.constName?.any
        [``Phrase, ``Var, ``Frame, ``Cells, ``Cell, ``RePPL.Inference.Marginal.Frame.Reads, ``Assignment].contains

/-- The maps a phrase's evaluation meets: those it names, and those their
definitions name. -/
meta def maps (phrase : Expr) : MetaM (Array Name) := do
  let mut found : Array Name := #[]
  let mut seen : Std.HashSet Name := {}
  let mut pending := phrase.getUsedConstants
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if ← mapLike name then
      found := found.push name
      if let some (.defnInfo information) := (← getEnv).find? name then
        pending := pending ++ information.value.getUsedConstants
  return found.qsort (·.toString < ·.toString)

/-- A term with each context in it stated as the literal list of its types.
The result is the term by definition. -/
meta def literalContexts (term : Expr) : MetaM Expr :=
  Meta.transform term (pre := fun term => do
    let some name := term.getAppFn.constName? | return .continue
    if term.hasLooseBVars || ((← getEnv).find? name).any (·.isCtor) then return .continue
    unless RePPL.Ch.Surface.Strengthen.isContextType (← whnfR (← inferType term)) do
      return .continue
    return .done (RePPL.Ch.Surface.Strengthen.literalContext
      (← RePPL.Ch.Surface.Strengthen.contextTypes term)))

/-- A phrase in normal form, each context in it a literal list, with the proof
that it is the phrase; no proof says it is the phrase by definition. -/
meta def certifiedPhrase (phrase : Expr) : MetaM (Expr × Option Expr) := do
  let (ready, proof) ← RePPL.Ch.Syntax.Binding.Materialize.Cache.certified phrase
    { unfoldNamespaces := ← maps phrase }
  let normal ← literalContexts ready
  if ready == phrase then return (normal, none)
  return (normal, some (← mkExpectedTypeHint proof (← mkEq phrase normal)))

/-- `function` at two arguments, each with the proof that it is the original. -/
meta def congruence (function : Expr) (arguments : Array (Expr × Expr × Option Expr)) :
    MetaM (Expr × Option Expr) := do
  let mut original := function
  let mut result := function
  let mut proof : Option Expr := none
  for (before, after, same) in arguments do
    proof ← match proof, same with
      | none, none => pure none
      | some functions, none => some <$> mkCongrFun functions before
      | none, some values => some <$> mkCongrArg result values
      | some functions, some values => some <$> mkCongr functions values
    original := mkApp original before
    result := mkApp result after
  return (result, proof)

/-- An evaluated frame's structure, its phrases in normal form, with the proof
that it is the evaluated term. -/
meta partial def certifiedData (term : Expr) : MetaM (Expr × Option Expr) := do
  let (head, type) ← typeHead term
  if type.isAppOf ``Phrase then return ← certifiedPhrase term
  unless head.any [``Frame, ``Cells, ``Cell, ``RePPL.Inference.Marginal.Frame.Reads].contains do return (term, none)
  let function := term.getAppFn
  let arguments := term.getAppArgs
  let stuck : MetaM (Expr × Option Expr) :=
    throwError "normal form: a frame's structure did not evaluate to a constructor{indentExpr term}"
  let some name := function.constName? | stuck
  let some (.ctorInfo information) := (← getEnv).find? name | stuck
  let parameters := arguments.extract 0 information.numParams
  let mut fields := #[]
  for field in arguments.extract information.numParams arguments.size do
    let (normal, same) ← certifiedData field
    fields := fields.push (field, normal, same)
  congruence (mkAppN function parameters) fields

/-- **A frame in normal form.** Its structure is evaluated to constructors
over literal contexts, and each phrase it holds is in the materialiser's normal
form. The proof says the normal frame is the frame. -/
meta def normalFrame (frame : Expr) : MetaM (Expr × Expr) := do
  let exposed ← evaluated frame
  let (normal, same) ← certifiedData exposed
  let proof ← match same with
    | some proof => pure proof
    | none => mkEqRefl exposed
  return (normal, ← mkExpectedTypeHint proof (← mkEq frame normal))

/-- A source phrase read through a normal frame: the residual phrase, and the
proof that the frame translates the phrase to it. `none` when the phrase reads
a cell. -/
meta def readThrough (frame phrase : Expr) : MetaM (Option (Expr × Expr)) := do
  let type ← whnfR (← inferType frame)
  let residual := type.getArg! 0
  let source := type.getArg! 1
  let latents := frame.getArg! 2
  let values ← evaluated (← mkAppM ``Reads.vals #[source, frame.getArg! 4])
  let called ← mkAppM ``Phrase.subst #[phrase, ← mkAppM ``Assignment.substitution #[values]]
  let (ready, same) ← certifiedPhrase called
  let same ← match same with
    | some proof => pure proof
    | none => mkEqRefl called
  let thin ← mkAppOptM ``frontThin #[some residual, some latents]
  let some (erased, drops) ← RePPL.Ch.Surface.Strengthen.dropsCertificate? thin ready | return none
  let proof ← mkAppOptM ``translate_of_drops
    #[none, none, none, some frame, some phrase, some ready, some erased, some same, some drops]
  return some (erased, proof)

/-- Where a derivation stands: the path of the statement it derives, the site
of the binder its result is bound to, and the labels of the latents before it,
each a literal. -/
structure Place where
  path : Expr
  binder : Expr
  labels : Expr

/-- A site or a list of labels evaluated to a literal, which it is by
definition. -/
meta def literal (term : Expr) : MetaM Expr := do
  let term ← instantiateMVars term
  if term.hasExprMVar then throwError "a path or a label is not determined{indentExpr term}"
  Meta.reduce term

/-- A derivation: the residual program, the frame after in normal form, the
labels of its latents, and the `Deriv`. -/
structure Derived where
  residual : Expr
  after : Expr
  labels : Expr
  proof : Expr

/-- A derivation with its frame after in normal form and its labels after
literal. The frame is replaced by `Deriv.exit`, which carries the equality. -/
meta def concluded (proof : Expr) : MetaM Derived := do
  let type ← instantiateMVars (← inferType proof)
  let arguments := type.getAppArgs
  let size := arguments.size
  let (normal, same) ← normalFrame arguments[size - 3]!
  let proof ← mkAppM ``Deriv.exit #[same, proof]
  let exposed ← evaluated arguments[size - 4]!
  let labels ← literal arguments[size - 1]!
  let stated := ((arguments.set! (size - 4) exposed).set! (size - 3) normal).set! (size - 1) labels
  let proof ← mkExpectedTypeHint proof (mkAppN type.getAppFn stated)
  return { residual := exposed, after := normal, labels, proof }

/-- A rule with its binders open. -/
structure Applied where
  rule : Name
  constant : Expr
  names : Array Name
  binders : Array Expr

/-- A rule, each binder a hole; with a count, only its first binders, for a
rule whose conclusion is itself a function. -/
meta def opened (rule : Name) (count : Option Nat := none) : MetaM Applied := do
  let constant ← mkConstWithFreshMVarLevels rule
  let type ← inferType constant
  let names := type.getForallBinderNames.toArray
  let (binders, _, _) ← match count with
    | some count => forallMetaBoundedTelescope type count
    | none => forallMetaTelescope type
  return { rule, constant, names, binders }

namespace Applied

/-- The binder of a name. -/
meta def binder (applied : Applied) (name : Name) : MetaM Expr := do
  let some index := applied.names.idxOf? name
    | throwError "{applied.rule} has no binder {name}"
  return applied.binders[index]!

/-- Fill the binder at a position, for a rule whose premises have no names. -/
meta def giveAt (applied : Applied) (index : Nat) (value : Expr) : MetaM Unit := do
  unless ← isDefEq applied.binders[index]! value do
    throwError "{applied.rule}: its binder {index} is not{indentExpr value}\nof type{indentExpr (← inferType value)}\nexpected{indentExpr (← instantiateMVars (← inferType applied.binders[index]!))}"

/-- Fill a binder. -/
meta def give (applied : Applied) (name : Name) (value : Expr) : MetaM Unit := do
  let binder ← applied.binder name
  unless ← isDefEq binder value do
    throwError "{applied.rule}: {name} is not{indentExpr value}\nof type{indentExpr (← inferType value)}\nexpected{indentExpr (← instantiateMVars (← inferType binder))}"

/-- The judgment the rule concludes, as far as its binders are filled. -/
meta def judgment (applied : Applied) : MetaM Expr := do
  instantiateMVars (← inferType (mkAppN applied.constant applied.binders))

/-- State the rule at a place, a frame before and a source program. -/
meta def before (applied : Applied) (place : Place) (frame source : Expr) : MetaM Unit := do
  let arguments := (← applied.judgment).getAppArgs
  let size := arguments.size
  unless ← isDefEq arguments[size - 6]! frame do
    throwError "{applied.rule} does not apply at the frame{indentExpr frame}\nit applies at{indentExpr arguments[size - 6]!}"
  unless ← isDefEq arguments[size - 5]! source do
    throwError "{applied.rule} does not derive{indentExpr source}\nit derives{indentExpr arguments[size - 5]!}"
  unless (← isDefEq arguments[0]! place.path) && (← isDefEq arguments[1]! place.binder) do
    throwError "{applied.rule} does not stand at the path{indentExpr place.path}"
  unless ← isDefEq arguments[size - 2]! place.labels do
    throwError "{applied.rule} does not apply at the labels{indentExpr place.labels}\nit applies at{indentExpr arguments[size - 2]!}"

/-- State the rule at a block's bases. -/
meta def bases (applied : Applied) (sourceBase residualBase : Expr) : MetaM Unit := do
  let arguments := (← applied.judgment).getAppArgs
  let size := arguments.size
  unless (← isDefEq arguments[size - 8]! sourceBase) && (← isDefEq arguments[size - 7]! residualBase) do
    throwError "{applied.rule} does not apply at these bases"

open Lean Elab Tactic in
/-- Close a binder left open by a tactic. -/
meta def close (applied : Applied) (name : Name) (tactic : Syntax) : TacticM Unit := do
  let goal := (← applied.binder name).mvarId!
  if ← goal.isAssigned then return
  let remaining ← Lean.Elab.Tactic.run goal (evalTactic tactic)
  unless remaining.isEmpty do
    throwError "{applied.rule}: {name} is left open{indentExpr (← instantiateMVars (← goal.getType))}"

/-- The rule's proof, every binder determined. -/
meta def proof (applied : Applied) : MetaM Expr := do
  let proof ← instantiateMVars (mkAppN applied.constant applied.binders)
  if proof.hasExprMVar then
    let open_ ← (applied.names.zip applied.binders).filterM fun (_, binder) => do
      return (← instantiateMVars binder).hasExprMVar
    throwError "{applied.rule}: not determined: {open_.map (·.1)}"
  return proof

end Applied

open Lean Elab Tactic in
/-- A rule applied at the binders given by name. A binder left open is closed
by the tactic given for its name, and every other binder is determined by
those. -/
meta def applyNamed (rule : Name) («given» : List (Name × Expr))
    (closing : List (Name × Syntax) := []) (count : Option Nat := none) : TacticM Expr := do
  let applied ← opened rule count
  for (name, value) in given do applied.give name value
  for (name, tactic) in closing do applied.close name tactic
  applied.proof

open Lean Elab Tactic in
/-- A statement's rule applied at a place and a normal frame: the binders given
by name, the rest closed by the tactics given or determined by those. -/
meta def leaf (rule : Name) (place : Place) (frame source : Expr) (closing : List (Name × Syntax))
    («given» : List (Name × Expr) := []) : TacticM Derived := do
  let applied ← opened rule
  applied.before place frame source
  for (name, value) in given do applied.give name value
  for (name, tactic) in closing do applied.close name tactic
  concluded (← applied.proof)

/-- A premise of a rule that is itself a derivation: where it stands, the frame
it is at in normal form, its bases and its source, and the way to fill it with
the derivation made there. -/
structure Premise where
  place : Place
  frame : Expr
  sourceBase : Expr
  residualBase : Expr
  source : Expr
  fill : Derived → MetaM Unit

/-- The premise of a name, once the binders its frame depends on are filled.
`known` is a frame already in normal form: a premise at exactly that frame takes
its derivation as it is, and any other frame is put in normal form and entered
by `Deriv.entry`, which carries the equality. -/
meta def Applied.premise (applied : Applied) (name : Name) (known : Option Expr := none) :
    MetaM Premise := do
  let binder ← applied.binder name
  let premise ← instantiateMVars (← inferType binder)
  let arguments := premise.getAppArgs
  let size := arguments.size
  let raw := arguments[size - 6]!
  if raw.hasExprMVar then
    throwError "{applied.rule}: the frame of {name} is not determined{indentExpr raw}"
  let (normal, same) ← if known == some raw then pure (raw, none) else do
    let (normal, same) ← normalFrame raw
    pure (normal, some same)
  let place : Place :=
    { path := ← literal arguments[0]!, binder := ← literal arguments[1]!
      labels := ← literal arguments[size - 2]! }
  return {
    place, frame := normal, sourceBase := arguments[size - 8]!, residualBase := arguments[size - 7]!
    source := arguments[size - 5]!
    fill := fun derived => do
      let proof ← match same with
        | some same => mkAppM ``Deriv.entry #[same, derived.proof]
        | none => pure derived.proof
      unless ← isDefEq binder proof do
        throwError "{applied.rule}: {name} takes{indentExpr (← instantiateMVars (← inferType binder))}\nand what was derived is{indentExpr (← instantiateMVars (← inferType derived.proof))}" }

/-- The residual program a rule states, once its binders are filled. -/
meta def Applied.residual (applied : Applied) : MetaM Expr := do
  let arguments := (← applied.judgment).getAppArgs
  return arguments[arguments.size - 4]!

/-- A block moved to another frame before its next statement: where it stands
there, the frame in normal form, the bases there, and the derivation at the
frame before from the derivation at the frame moved to. -/
structure Moved where
  place : Place
  frame : Expr
  sourceBase : Expr
  residualBase : Expr
  back : Derived → Lean.Elab.Tactic.TacticM Derived

open Lean Elab Tactic in
/-- A rule that derives a block from the block at another frame, applied at a
normal frame. `inner` names the binder that takes the derivation there. -/
meta def moved (rule inner : Name) (place : Place) (sourceBase residualBase frame source : Expr)
    («given» : List (Name × Expr)) (closing : List (Name × Syntax)) : TacticM Moved := do
  let applied ← opened rule
  applied.before place frame source
  applied.bases sourceBase residualBase
  for (name, value) in given do applied.give name value
  for (name, tactic) in closing do applied.close name tactic
  let premise ← applied.premise inner
  return {
    place := premise.place, frame := premise.frame, sourceBase := premise.sourceBase
    residualBase := premise.residualBase
    back := fun derived => do
      premise.fill derived
      return { derived with residual := ← applied.residual, proof := ← applied.proof } }

/-- Whether a term is a phrase constructor of a name, under either spelling,
at its arguments. -/
meta def headed (term : Expr) (head : String) (arity : Nat) : Bool :=
  term.getAppNumArgs == arity && term.getAppFn.constName?.any fun name =>
    name == .str ``Phrase head || name == .str ``Code head

/-- The context arguments of a frame's type: the residual and the source. -/
meta def frameContexts (frame : Expr) : MetaM (Expr × Expr) := do
  let type ← whnfR (← inferType frame)
  return (type.getArg! 0, type.getArg! 1)

/-- What each source variable of a normal frame reads, the newest first. -/
meta partial def readValues (frame : Expr) : MetaM (Array Expr) := do
  let (_, source) ← frameContexts frame
  let values ← evaluated (← mkAppM ``Reads.vals #[source, frame.getArg! 4])
  let rec listed (values : Expr) (found : Array Expr) : MetaM (Array Expr) := do
    if values.isAppOf ``Assignment.cons then
      listed values.appArg! (found.push values.appFn!.appArg!)
    else return found
  listed values #[]

/-- The cells of a normal frame, the newest first. -/
meta partial def cellList (cells : Expr) (found : Array Expr := #[]) : Array Expr :=
  if cells.isAppOf ``Cells.cons then cellList cells.appArg! (found.push cells.appFn!.appArg!)
  else found

/-- The variable nodes of a term. -/
meta partial def variableNodes (term : Expr) :
    StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains term then return
  modify fun (seen, found) => (seen.insert term, found)
  if term.isAppOfArity ``Phrase.var 3 then
    modify fun (seen, found) => (seen, found.push term)
  else
    match term with
    | .app function argument => variableNodes function; variableNodes argument
    | .lam _ domain body _ => variableNodes domain; variableNodes body
    | .mdata _ body => variableNodes body
    | _ => pure ()

/-- The variables of its own context that a normal phrase reads, each by its
position from the newest, in order. -/
meta def variablesOf (phrase : Expr) : MetaM (Array Nat) := do
  let type ← whnfR (← inferType phrase)
  let size := (← RePPL.Ch.Surface.Strengthen.contextTypes (type.getArg! 0)).size
  let ((), (_, nodes)) := (variableNodes phrase).run ({}, #[])
  let mut found : Array Nat := #[]
  for node in nodes do
    let under := (← RePPL.Ch.Surface.Strengthen.contextTypes (node.getArg! 0)).size
    let index ← RePPL.Ch.Surface.Strengthen.variableIndex (node.getArg! 2)
    if under ≤ index + size then
      let position := index + size - under
      unless found.contains position do found := found.push position
  return found.qsort (· < ·)

open RePPL.Ch.Surface.Strengthen in
/-- A variable of a context given by its types, as a value. -/
meta def variableValue (types : Array Expr) (index : Nat) : Expr :=
  mkApp3 (mkConst ``Phrase.var) (literalContext types) types[index]! (literalVariable types index)

open RePPL.Ch.Surface.Strengthen in
/-- Values over `target`, one for each variable of a context. -/
meta def assignment (target : Array Expr) (values : Array Expr) : MetaM Expr := do
  let mut result ← mkAppOptM ``Assignment.nil #[some (literalContext target)]
  for value in values.reverse do
    result ← mkAppM ``Assignment.cons #[value, result]
  return result

open RePPL.Ch.Surface.Strengthen in
/-- The thinning of a context that keeps the variables at the given positions. -/
meta def thinTo (types : Array Expr) (kept : Array Nat) : Expr := Id.run do
  let mut thin := mkApp (mkConst ``Drops.Thin.refl) (literalContext #[])
  let mut source : Array Expr := #[]
  let mut target : Array Expr := #[]
  for offset in [0:types.size] do
    let index := types.size - 1 - offset
    let ty := types[index]!
    if kept.contains index then
      thin := mkApp4 (mkConst ``Drops.Thin.keep) (literalContext source) (literalContext target) ty thin
      target := #[ty] ++ target
    else
      thin := mkApp4 (mkConst ``Drops.Thin.drop) (literalContext source) (literalContext target) ty thin
    source := #[ty] ++ source
  return thin

/-- The type of a value. -/
meta def valueType (value : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType value)
  return (← whnfR (type.getArg! 1)).appArg!

/-- Concrete cells are defined: each place and statistic is safe. -/
macro "cells_defined" : tactic =>
  `(tactic| repeat (first
      | exact trivial
      | (refine RePPL.Inference.Marginal.Frame.Tactic.Cells.Defined.cons ?_ ?_ ?_)
      | value_safe))

/-- Each value of an assignment is safe. -/
syntax "each_safe" : tactic

macro_rules
  | `(tactic| each_safe) => `(tactic| first
      | (refine Assignment.forall_cons (motive := fun _ _ value => Safe value Measure.Set.univ) ?_ ?_
         · value_safe
         · each_safe)
      | (intro _ boundVar; cases boundVar))

open Lean Meta in
/-- Where two terms first differ. -/
meta partial def differing (left right : Expr) : MetaM MessageData := do
  if left == right then return m!"same"
  match left, right with
  | .app f a, .app g b =>
      if f != g then differing f g else differing a b
  | _, _ => return m!"{left}\nagainst\n{right}"

/-- Normalize `value` and build a `DropFront` proof (`PartialRenaming.renameOption value (dropFront latents) = some erased`). -/
meta def dropFrontProof (latents residual value : Expr) : MetaM (Option (Expr × Expr)) := do
  let (ready, same?) ← certifiedPhrase value
  let thin ← mkAppOptM ``frontThin #[some residual, some latents]
  let some (erased, drops) ← RePPL.Ch.Surface.Strengthen.dropsCertificate? thin ready | return none
  let same ← match same? with
    | some p => pure p
    | none => mkEqRefl value
  let proof ← mkAppOptM ``renameOption_of_drops
    #[some residual, none, some latents, some value, some ready, some erased, some same, some drops]
  return some (erased, proof)

/-- Normalize `value` and build a `dropHead` proof (`PartialRenaming.renameOption value dropHead = some erased`). -/
meta def dropHeadProof (headTy tailCtx value : Expr) : MetaM (Option (Expr × Expr)) := do
  let (ready, same?) ← certifiedPhrase value
  let thin ← mkAppM ``headThin #[headTy, tailCtx]
  let some (erased, drops) ← RePPL.Ch.Surface.Strengthen.dropsCertificate? thin ready | return none
  let same ← match same? with
    | some p => pure p
    | none => mkEqRefl value
  let proof ← mkAppOptM ``renameOption_dropHead_of_drops
    #[none, some headTy, some tailCtx, some value, some ready, some erased, some same, some drops]
  return some (erased, proof)

/-- Build `UnreadOutside reads index inner` by skipping `inner` newest source variables and
certifying `Drops` under `dropAtThin` on the remaining reads without unfolding family calls. -/
meta partial def buildUnreadOutside (residual latents indexExpr reads : Expr) (inner : Nat) :
    MetaM Expr := do
  let reads ← whnfR reads
  if reads.isAppOf ``Reads.nil then
    mkAppOptM ``DerivRules.unreadOutside_nil
      #[some residual, none, some latents, some indexExpr, some (mkNatLit inner)]
  else if reads.isAppOf ``Reads.same then
    mkAppOptM ``DerivRules.unreadOutside_same
      #[none, some residual, none, some latents, some (reads.getArg! 3), some indexExpr, some (mkNatLit inner)]
  else if reads.isAppOf ``Reads.cons then
    let value := reads.getArg! 4
    let rest := reads.getArg! 5
    if inner > 0 then
      let tail ← buildUnreadOutside residual latents indexExpr rest (inner - 1)
      mkAppM ``DerivRules.unreadOutside_succ #[tail]
    else
      let thin ← mkAppOptM ``DerivRules.dropAtThin #[some residual, some latents, none, some indexExpr]
      let (ready, _) ← certifiedPhrase value
      let some (_, drops) ← RePPL.Ch.Surface.Strengthen.dropsCertificate? thin ready
        | throwError "unreadOutside: an outer read mentions the cell being forced{indentExpr value}"
      let tail ← buildUnreadOutside residual latents indexExpr rest 0
      mkAppM ``DerivRules.unreadOutside_cons #[drops, tail]
  else
    throwError "unreadOutside: reads not in normal form{indentExpr reads}"

/-- Build `Cells.Rebase` at position `pos` (0 = head). -/
meta def buildRebase (pos : Nat) : MetaM (TSyntax `tactic) := do
  let mut tac ← `(tactic| exact Absorb.Cells.Rebase.head)
  for _ in [0:pos] do
    tac ← `(tactic| (apply Absorb.Cells.Rebase.tail; $tac))
  return tac

/-- Build `Cells.Stored` storing ONLY the cell at position `pos` (0 = head) and keeping all others. -/
meta def buildStoredAt (pos : Nat) : MetaM (TSyntax `tactic) := do
  let mut tac ← `(tactic| exact Store.Cells.Stored.store (Store.Cells.Stored.refl _))
  for _ in [0:pos] do
    tac ← `(tactic| (apply Store.Cells.Stored.keep; $tac))
  return tac

/-- Unpack a cell's `DrawFamily` into `(baseCellFamily, isStored, tableArgs?)` where
`tableArgs? = some (keyType, valueEvidence, innerCellFamily)` for a table cell. -/
meta partial def unpackCellFamily (drawFamily : Expr) :
    MetaM (Option (Expr × Bool × Option (Expr × Expr × Expr))) := do
  let df ← Facts.normalizeFamily drawFamily
  let cf? : Option Expr ←
    if df.isAppOf ``RePPL.Inference.Marginal.CellFamily.toDrawFamily then
      pure (some df.appArg!)
    else if let .proj ``RePPL.Inference.Marginal.CellFamily 0 inner := df then
      pure (some inner)
    else
      let dfR ← whnfR df
      if dfR != df then return ← unpackCellFamily dfR
      pure none
  let some cf := cf? | return none
  let mut cf := cf.consumeMData
  let mut isStored := false
  if cf.isAppOf ``RePPL.Inference.Marginal.CellFamily.store then
    isStored := true
    cf := cf.appArg!.consumeMData
  else
    let cfR ← whnfR cf
    if cfR.isAppOf ``RePPL.Inference.Marginal.CellFamily.store then
      isStored := true
      cf := cfR.appArg!.consumeMData
  return some (cf, isStored, ← Facts.tableArgs? cf)

/-- Fast syntactic + reducible equality check on two family expressions (never unfolds programs). -/
meta def sameFamily (a b : Expr) : MetaM Bool := do
  let a ← Facts.normalizeFamily a
  let b ← Facts.normalizeFamily b
  if a == b then return true
  withoutModifyingState (withReducible (isDefEq a b))

/-- Whether a `Phrase.subst`/`Phrase.call` source matches a fact pattern's callee without unfolding. -/
meta def matchesFactCallee (factCallee : Option Expr) (exposed : Expr) : Bool :=
  match factCallee with
  | none => true
  | some head =>
      if exposed.isAppOfArity ``Phrase.subst 5 then
        Facts.agrees head (exposed.getArg! 2).consumeMData
      else if exposed.isAppOfArity ``Phrase.call 5 then
        Facts.agrees head (exposed.getArg! 3).consumeMData
      else false

open Lean Elab Tactic in
/-- Close a `LinearAt` goal on a normal frame. -/
meta def solveLinearAt (goal : MVarId) (keyed : Bool) : TacticM Unit := do
  let tac ← if keyed then
      `(tactic| first
        | exact RePPL.Inference.Marginal.Linear.LinearAt.mul (by rfl)
        | exact RePPL.Inference.Marginal.Linear.LinearAt.one
        | exact RePPL.Inference.Marginal.Linear.LinearAt.cell
            (RePPL.Inference.Marginal.Linear.LinearAt.mul rfl) rfl
        | exact RePPL.Inference.Marginal.Linear.LinearAt.cell
            RePPL.Inference.Marginal.Linear.LinearAt.one rfl
        | exact RePPL.Inference.Marginal.Marginalize.Linear.linear_affine)
    else
      `(tactic| first
        | exact RePPL.Inference.Marginal.Linear.LinearAt.cell
            (RePPL.Inference.Marginal.Linear.LinearAt.mul rfl) rfl
        | exact RePPL.Inference.Marginal.Linear.LinearAt.cell
            RePPL.Inference.Marginal.Linear.LinearAt.one rfl
        | exact RePPL.Inference.Marginal.Marginalize.Linear.linear_affine
        | exact RePPL.Inference.Marginal.Linear.LinearAt.mul rfl
        | exact RePPL.Inference.Marginal.Linear.LinearAt.one)
  let remaining ← Lean.Elab.Tactic.run goal (evalTactic tac)
  unless remaining.isEmpty do
    throwError "interpret: could not close LinearAt{indentExpr (← instantiateMVars (← goal.getType))}"

/-- Assign a typeclass binder `mvar` if its type is a class, falling back to `Classical.decEq`
for `DecidableEq` on opaque carrier types (e.g. `(space key).Carrier`). -/
meta def tryAssignClass (mvar : MVarId) : MetaM Unit := do
  let ty ← instantiateMVars (← mvar.getType)
  if (← isClass? ty).isSome then
    if let some inst ← synthInstance? ty then
      mvar.assign inst
    else if ty.isAppOf ``DecidableEq then
      let reduced ← whnf ty.appArg!
      if let some inst ← synthInstance? (mkApp ty.appFn! reduced) then
        mvar.assign inst
      else
        mvar.assign (← mkAppM ``Classical.typeDecidableEq #[ty.appArg!])

open Lean Elab Tactic in
/-- Discharge all open premise binders of a registered `@[frame_fact]` theorem application. -/
meta def closeFactPremises (applied : Applied) (frame : Expr) (keyed : Bool := false) :
    TacticM Expr := do
  for index in [0:applied.binders.size] do
    let mvar := applied.binders[index]!.mvarId!
    if ← mvar.isAssigned then continue
    let ty ← instantiateMVars (← mvar.getType)
    let ty :=
      if ty.isAppOfArity ``autoParam 2 || ty.isAppOfArity ``optParam 2 then ty.appFn!.appArg!
      else ty
    let tyWhnf ← whnfR ty
    if let some (_, lhs, _) := tyWhnf.eq? then
      if lhs.isAppOf ``Frame.translate then
        let some (_, proof) ← readThrough frame lhs.appArg!
          | throwError "{applied.rule}: could not translate{indentExpr lhs.appArg!}"
        unless ← isDefEq (← inferType proof) ty do
          throwError "{applied.rule}: translation mismatch{indentExpr ty}"
        mvar.assign proof
      else
        let remaining ← Lean.Elab.Tactic.run mvar (evalTactic (← `(tactic| first | rfl | computed_rfl)))
        unless remaining.isEmpty do
          throwError "{applied.rule}: equation left open{indentExpr ty}"
    else if tyWhnf.isAppOf ``RePPL.Inference.Marginal.Linear.LinearAt then
      solveLinearAt mvar keyed
    else if tyWhnf.isAppOf ``Safe then
      let remaining ← Lean.Elab.Tactic.run mvar (evalTactic (← `(tactic| value_safe)))
      unless remaining.isEmpty do
        throwError "{applied.rule}: safety left open{indentExpr ty}"
    else if ← isProp tyWhnf then
      let remaining ← Lean.Elab.Tactic.run mvar (evalTactic (← `(tactic| first | decide | rfl | safe)))
      unless remaining.isEmpty do
        throwError "{applied.rule}: proposition left open{indentExpr ty}"
    else
      tryAssignClass mvar
  applied.proof

/-- Convert a closed 1-3 argument `Phrase.call callee args` (or a `Phrase.unary` wrapping one,
such as `Val.widen` around `normalDensity`) to `callee.subst args.substitution` with a
definitional proof `rewritten = term`. -/
meta partial def callToSubst? (origTerm : Expr) : MetaM (Option (Expr × Expr)) := do
  let term := (← whnfR origTerm).consumeMData
  if term.isAppOfArity ``Phrase.call 5 then
    let some call := RePPL.Ch.Surface.Call.read? term | return none
    let some (values, .empty) := call.written? | return none
    unless 1 ≤ values.size && values.size ≤ 3 do return none
    let args := term.getAppArgs
    let subst := mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.substitution)
      args[0]! args[1]! args[4]!
    let rewritten := mkApp5 (mkConst ``Phrase.subst) args[0]! args[2]! args[3]! args[1]! subst
    let eq ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq rewritten origTerm)
    return some (rewritten, eq)
  if term.isAppOfArity ``Phrase.unary 5 then
    let args := term.getAppArgs
    let some (inner', _) ← callToSubst? args[4]! | return none
    let rewritten := mkAppN term.getAppFn (args.set! 4 inner')
    let eq ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq rewritten origTerm)
    return some (rewritten, eq)
  return none

/-- Transport a `DrawsAs`/`ChainsAs`/`ScoresAt` proof across equality of its `size - 4` argument. -/
meta def transportFactArg (proof rewritten eq : Expr) : MetaM Expr := do
  let pTy ← instantiateMVars (← inferType proof)
  let args := pTy.getAppArgs
  let motive ← withLocalDeclD `m (← inferType rewritten) fun m =>
    mkLambdaFVars #[m] (mkAppN pTy.getAppFn (args.set! (args.size - 4) m))
  mkEqNDRec motive proof eq

open Lean Elab Tactic in
/-- Apply a registered `@[frame_fact]` `DrawsAs` theorem (handling `Code.mem` tables via `draws_table`). -/
meta partial def applyDrawFact (known : Facts.Facts) (frame source : Expr) (allowNamed : Bool) :
    TacticM Expr := do
  let (_, exposed, _) ← sourceForm source
  if let some (rewritten, eq) ← callToSubst? exposed then
    let proof ← applyDrawFact known frame rewritten allowNamed
    return ← transportFactArg proof rewritten eq
  if headed exposed "mem" 5 then
    let (_, sourceContext) ← frameContexts frame
    let keyTy := exposed.getArg! 1
    let keyType := exposed.getArg! 3
    let body := exposed.getArg! 4
    let some (inner, ignoresKey) ← dropFrontProof (RePPL.Ch.Surface.Strengthen.literalContext #[keyTy])
        sourceContext body
      | throwError "defer table: memo body reads its key{indentExpr body}"
    let innerDraws ← applyDrawFact known frame inner allowNamed
    let applied ← opened ``RePPL.Inference.Marginal.Frame.Table.draws_table
    applied.give `keyType keyType
    applied.give `ignoresKey ignoresKey
    applied.give `draws innerDraws
    applied.close `valueEvidence (← `(tactic| evidence_search))
    applied.close `bodySafe (← `(tactic| safe))
    for binder in applied.binders do
      let mvar := binder.mvarId!
      if ← mvar.isAssigned then continue
      tryAssignClass mvar
    return ← applied.proof
  let mut notes : Array MessageData := #[]
  for fact in known.facts do
    if fact.pattern.kind != .draws then continue
    if fact.pattern.named && !allowNamed then continue
    unless matchesFactCallee fact.pattern.callee exposed do continue
    let saved ← saveState
    try
      let applied ← opened fact.pattern.declaration
      let concl ← applied.judgment
      let args := concl.getAppArgs
      let size := args.size
      unless ← withReducible (isDefEq args[size - 5]! frame) do saved.restore; continue
      unless ← withReducible (isDefEq args[size - 4]! exposed) do saved.restore; continue
      return ← closeFactPremises applied frame
    catch err =>
      saved.restore
      notes := notes.push m!"{fact.pattern.declaration}: {err.toMessageData}"
  let detail := if notes.isEmpty then m!"" else m!"\ntried:\n" ++ MessageData.joinSep notes.toList "\n"
  throwError "defer: no registered `@[frame_fact]` draw theorem applies to{indentExpr exposed}{detail}"

open Lean Elab Tactic in
/-- Apply a registered `@[frame_fact]` `ChainsAs` theorem and return `(chainsProof, flipsProof)`. -/
meta partial def applyChainFact (known : Facts.Facts) (frame source : Expr) : TacticM (Expr × Expr) := do
  let (_, exposed, _) ← sourceForm source
  if let some (rewritten, eq) ← callToSubst? exposed then
    let (chainsProof, flipsProof) ← applyChainFact known frame rewritten
    return (← transportFactArg chainsProof rewritten eq, flipsProof)
  let mut notes : Array MessageData := #[]
  for fact in known.facts do
    if fact.pattern.kind != .chains then continue
    unless matchesFactCallee fact.pattern.callee exposed do continue
    let saved ← saveState
    try
      let applied ← opened fact.pattern.declaration
      let concl ← applied.judgment
      let args := concl.getAppArgs
      let size := args.size
      unless ← withReducible (isDefEq args[size - 5]! frame) do saved.restore; continue
      unless ← withReducible (isDefEq args[size - 4]! exposed) do saved.restore; continue
      let latents ← RePPL.Ch.Surface.Strengthen.contextTypes (frame.getArg! 2)
      let headVar := RePPL.Ch.Surface.Strengthen.literalVariable latents 0
      unless ← withReducible (isDefEq args[size - 3]! headVar) do saved.restore; continue
      let parent ← Facts.chainParent args[size - 2]!.appArg!
      let head := (cellList (frame.getArg! 3))[0]!
      unless ← isDefEq parent (head.getArg! 4) do saved.restore; continue
      let chainsProof ← closeFactPremises applied frame
      let concl ← instantiateMVars (← inferType chainsProof)
      let kernel := concl.getAppArgs[concl.getAppNumArgs - 2]!
      let chain := kernel.appArg!
      let some flipsProof ← known.findFlips? chain
        | throwError "extend: no registered `@[frame_fact]` Chain.Flips theorem for{indentExpr chain}"
      return (chainsProof, flipsProof)
    catch err =>
      saved.restore
      notes := notes.push m!"{fact.pattern.declaration}: {err.toMessageData}"
  let detail := if notes.isEmpty then m!"" else m!"\ntried:\n" ++ MessageData.joinSep notes.toList "\n"
  throwError "extend: no registered `@[frame_fact]` chain theorem applies to{indentExpr exposed}{detail}"

open Lean Elab Tactic in
meta def scoreAtKey (keyType valueEvidence family frame weight tableVar innerProof : Expr) :
    TacticM Expr := do
  let atKey ← opened ``RePPL.Inference.Marginal.Frame.Table.ScoresAt.atKey
  atKey.give `keyType keyType
  atKey.give `valueEvidence valueEvidence
  atKey.give `F family
  atKey.give `b frame
  atKey.give `weight weight
  atKey.give `table tableVar
  for binder in atKey.binders do
    let mvar := binder.mvarId!
    if ← mvar.isAssigned then continue
    tryAssignClass mvar
  let scoresHole := (← atKey.binder `scores).mvarId!
  let innerTarget ← instantiateMVars (← scoresHole.getType)
  let innerProofTy ← instantiateMVars (← inferType innerProof)
  let innerProof ←
    if ← withReducible (isDefEq innerProofTy innerTarget) then
      pure innerProof
    else
      let iArgs := innerProofTy.getAppArgs
      let rawReading := iArgs[iArgs.size - 3]!
      let eq ←
        if rawReading.isAppOfArity ``Phrase.subst 5 &&
            (rawReading.getArg! 4).eta.isAppOf ``RePPL.Inference.Marginal.Frame.Reads.subst then
          let innerPhrase := rawReading.getArg! 2
          let (_, sourceCtx) ← frameContexts frame
          let vals ← evaluated (← mkAppM ``Reads.vals #[sourceCtx, frame.getArg! 4])
          let called ← mkAppM ``Phrase.subst #[innerPhrase, ← mkAppM ``Assignment.substitution #[vals]]
          let (ready, same?) ← certifiedPhrase called
          let callEq ← mkAppM ``call_vals #[frame.getArg! 4, innerPhrase]
          let stepEq ← match same? with
            | some p => mkEqTrans (← mkEqSymm callEq) p
            | none => mkEqSymm callEq
          mkExpectedTypeHint stepEq (← mkEq rawReading ready)
        else
          let (_, eq?) ← certifiedPhrase rawReading
          let some eq := eq? | throwError "absorb table: reading did not normalize"
          pure eq
      let motive ← withLocalDeclD `r (← inferType rawReading) fun r =>
        mkLambdaFVars #[r] (mkAppN innerProofTy.getAppFn (iArgs.set! (iArgs.size - 3) r))
      let transported ← mkEqNDRec motive innerProof eq
      unless ← isDefEq (← inferType transported) innerTarget do
        throwError "absorb table: normalized reading mismatch:\ngot{indentExpr (← inferType transported)}\nexpected{indentExpr (← instantiateMVars innerTarget)}"
      pure transported
  scoresHole.assign innerProof
  atKey.proof

open Lean Elab Tactic in
/-- Apply a registered `@[frame_fact]` `ScoresAt` theorem for the cell at `pos` in `frame`, returning
`(scoresProof, absorbsProof, isStored)`. -/
meta partial def applyScoreFact (known : Facts.Facts) (frame weight : Expr) (pos : Nat) (anyWeight : Bool) :
    TacticM (Expr × Expr × Bool) := do
  if !anyWeight then
    if let some (rewritten, eq) ← callToSubst? weight then
      let (scoresProof, absorbsProof, isStored) ← applyScoreFact known frame rewritten pos anyWeight
      return (← transportFactArg scoresProof rewritten eq, absorbsProof, isStored)
  let (residualContext, _) ← frameContexts frame
  let latentsExpr := frame.getArg! 2
  let latents ← RePPL.Ch.Surface.Strengthen.contextTypes latentsExpr
  let indexExpr := RePPL.Ch.Surface.Strengthen.literalVariable latents pos
  let cells := cellList (frame.getArg! 3)
  let cell := cells[pos]!
  let some (cf, isStored, table?) ← unpackCellFamily (cell.getArg! 4)
    | throwError "absorb: cell {pos} is not a CellFamily{indentExpr (cell.getArg! 4)}"
  let table? := if anyWeight then none else table?
  let base := match table? with
    | some (_, _, inner) => inner
    | none => cf
  let drawFam ← mkAppM ``CellFamily.toDrawFamily #[base]
  let inFrontVar ← mkAppOptM ``RePPL.Ch.Syntax.Binding.Append.inFront
    #[some residualContext, some latentsExpr, none, some indexExpr]
  let readingVar ← mkAppM ``Phrase.var #[inFrontVar]
  let mut notes : Array MessageData := #[]
  for fact in known.facts do
    unless fact.pattern.kind == .scores && fact.pattern.anyWeight == anyWeight do continue
    unless ← sameFamily fact.pattern.family drawFam do continue
    let saved ← saveState
    try
      let applied ← opened fact.pattern.declaration
      let args := (← applied.judgment).getAppArgs
      let size := args.size
      unless ← withReducible (isDefEq args[size - 5]! frame) do saved.restore; continue
      unless ← withReducible (isDefEq args[size - 4]! weight) do saved.restore; continue
      if anyWeight then
        unless ← withReducible (isDefEq args[size - 3]! readingVar) do saved.restore; continue
      let scores ← closeFactPremises applied frame table?.isSome
      let family ← instantiateMVars args[size - 2]!.appArg!
      unless ← sameFamily (← mkAppM ``CellFamily.toDrawFamily #[family]) drawFam do
        saved.restore
        continue
      let some absorbs ← known.findAbsorbs? family
        | throwError "absorb: no registered `@[frame_fact]` CellFamily.Absorbs theorem for{indentExpr family}"
      match table? with
      | none => return (scores, absorbs, isStored)
      | some (keyType, valueEvidence, _) =>
          let scores ← scoreAtKey keyType valueEvidence family frame weight readingVar scores
          let absorbs ← mkAppM ``CellFamily.table_absorbs #[keyType, family, valueEvidence, absorbs]
          return (scores, absorbs, isStored)
    catch err =>
      saved.restore
      notes := notes.push m!"{fact.pattern.declaration}: {err.toMessageData}"
  let detail := if notes.isEmpty then m!"" else m!"\ntried:\n" ++ MessageData.joinSep notes.toList "\n"
  throwError "absorb: no registered `@[frame_fact]` score theorem applies to{indentExpr weight}{detail}"

/-- The applications of a variable in a phrase at its own context. -/
meta partial def applications (context e : Expr) : MetaM (Array (Expr × Expr)) := do
  let mut found := #[]
  if e.isAppOf ``Phrase.app then
    let arguments := e.getAppArgs
    let function := arguments[arguments.size - 2]!
    if function.isAppOf ``Phrase.var then
      let here := (← whnfR (← inferType e)).appFn!.appArg!
      if ← isDefEq here context then found := found.push (function, arguments[arguments.size - 1]!)
  for argument in e.getAppArgs do found := found ++ (← applications context argument)
  return found

/-- The keys a statement reads a frame's newest latent at, read through the frame. -/
meta def newestKeys (frame M : Expr) : MetaM (Array (Expr × Expr)) := do
  let (residualContext, _) ← frameContexts frame
  let latentsExpr := frame.getArg! 2
  let context := (← whnfR (← inferType M)).appFn!.appArg!
  let mut found := #[]
  for (function, argument) in ← applications context M do
    let fnRead ← mkAppM ``Phrase.subst #[function, ← mkAppM ``RePPL.Inference.Marginal.Frame.Reads.subst #[frame.getArg! 4]]
    let (fnNorm, _) ← certifiedPhrase fnRead
    unless fnNorm.isAppOf ``Phrase.var && fnNorm.appArg!.isAppOf ``Var.head do continue
    let argRead ← mkAppM ``Phrase.subst #[argument, ← mkAppM ``RePPL.Inference.Marginal.Frame.Reads.subst #[frame.getArg! 4]]
    let (atNorm, _) ← certifiedPhrase argRead
    if let some (key, _) ← dropFrontProof latentsExpr residualContext atNorm then
      found := found.push (atNorm, key)
  return found

/-- The keys a table statistic holds a value at, newest first. -/
meta partial def heldKeys (place : Expr) : MetaM (Array Expr) := do
  let (place, _) ← certifiedPhrase place
  unless place.isAppOf ``Phrase.pair do return #[]
  let store := place.getAppArgs[place.getAppNumArgs - 2]!
  unless store.isAppOf ``Phrase.roll do return #[]
  let cons := store.getAppArgs[store.getAppNumArgs - 1]!
  if cons.getAppNumArgs == 0 then return #[]
  let cell := cons.getAppArgs[cons.getAppNumArgs - 1]!
  unless cell.isAppOf ``Phrase.pair do return #[]
  let entry := cell.getAppArgs[cell.getAppNumArgs - 2]!
  let rest := cell.getAppArgs[cell.getAppNumArgs - 1]!
  unless entry.isAppOf ``Phrase.pair do return #[]
  unless (entry.getAppArgs[entry.getAppNumArgs - 1]!).isAppOf ``Phrase.inr do return #[]
  let older ← if rest.isAppOf ``Phrase.projectFirst then heldKeys rest.appArg! else pure #[]
  return #[entry.getAppArgs[entry.getAppNumArgs - 2]!] ++ older

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- Build `(kept, selected, keptSafe, capturedValues, body, captures)` for closing `frame`
at bases `(sourceBase, residualBase)`. `keptSafe` projects every kept cell's `place` safety
directly from `frame.Defined` without invoking `value_safe` on cell places. -/
meta def prepareClose (sourceBase residualBase frame : Expr) :
    TacticM (Expr × Expr × Expr × Expr × Expr × Expr) := do
  let (residualContext, sourceContext) ← frameContexts frame
  let residual ← contextTypes residualContext
  let source ← contextTypes sourceContext
  let latents ← contextTypes (frame.getArg! 2)
  let sourceKept ← contextTypes ((← whnfR (← inferType sourceBase)).getArg! 0)
  let base ← contextTypes ((← whnfR (← inferType residualBase)).getArg! 0)
  let values ← readValues frame
  let keptValues := #[values[0]!] ++ values.extract (source.size - sourceKept.size) source.size
  let cells := cellList (frame.getArg! 3)
  let read ← keptValues.mapM fun value => variablesOf value
  let mut live : Array Nat := #[]
  let mut pending : Array Nat := read.flatten.filter (· < latents.size)
  while !pending.isEmpty do
    let index := pending.back!
    pending := pending.pop
    if live.contains index then continue
    live := live.push index
    for position in ← variablesOf (cells[index]!.getArg! 7) do
      if 0 < position then pending := pending.push (index + position)
  let keptCells := (Array.range latents.size).filter live.contains
  let keptLatents := keptCells.map (latents[·]!)
  let bound (position : Nat) : Bool :=
    latents.size ≤ position && position < latents.size + (residual.size - base.size)
  let mut holes : Array (Bool × Nat) := #[]
  for index in [0:keptValues.size] do
    let reads := read[index]!
    if reads.all (latents.size ≤ ·) && (index == 0 || reads.any bound) then
      holes := holes.push (true, index)
    else
      for position in reads do
        if bound position && !holes.contains (false, position) then
          holes := holes.push (false, position)
  let whole ← holes.mapM fun (whole, at_) => do
    if whole then valueType keptValues[at_]! else pure residual[at_ - latents.size]!
  let target := keptLatents ++ whole ++ base
  let front ← mkAppOptM ``frontThin #[some residualContext, some (frame.getArg! 2)]
  let captured ← holes.mapM fun (whole, at_) => do
    if whole then
      let some (erased, _) ← dropsCertificate? front keptValues[at_]!
        | throwError "block end: a captured value reads a cell"
      pure erased
    else pure (variableValue residual (at_ - latents.size))
  let mut bodies : Array Expr := #[]
  for index in [0:keptValues.size] do
    if let some hole := holes.idxOf? (true, index) then
      bodies := bodies.push (variableValue target (keptLatents.size + hole))
    else
      let reads := read[index]!
      let some (thinned, _) ← dropsCertificate? (thinTo (latents ++ residual) reads) keptValues[index]!
        | throwError "block end: a kept value could not be thinned"
      let targets ← reads.mapM fun position => do
        if position < latents.size then pure (variableValue target (keptCells.idxOf position))
        else if bound position then
          let some hole := holes.idxOf? (false, position)
            | throwError "block end: a bound variable is not captured"
          pure (variableValue target (keptLatents.size + hole))
        else
          pure (variableValue target
            (keptLatents.size + holes.size + (position - latents.size - (residual.size - base.size))))
      let moved ← mkAppM ``Phrase.subst
        #[thinned, ← mkAppM ``Assignment.substitution #[← assignment target targets]]
      bodies := bodies.push (← certifiedPhrase moved).1
  let mut kept := mkConst ``RePPL.Inference.Marginal.Frame.Thin.nil
  let mut selected ← applyNamed ``Cells.Selected.nil [(`Δ, residualContext)]
  let mut keptDefined ← mkAppOptM ``DerivRules.cellsDefined_of_selected_nil #[some residualContext]
  let mut inner : Array Expr := #[]
  let mut outer : Array Expr := #[]
  for offset in [0:latents.size] do
    let index := latents.size - 1 - offset
    let ty := latents[index]!
    let cell := cells[index]!
    if live.contains index then
      let statistic := cell.getArg! 7
      let positions := #[0] ++ (keptCells.filter (index < ·)).map (· - index)
      let sameTail := inner.size == outer.size
      let thinned ← if sameTail then pure statistic else do
        let some (thinned, _) ← dropsCertificate? (thinTo (#[cell.getArg! 5] ++ outer) positions) statistic
          | throwError "block end: a kept cell's statistic reads a cell forgotten"
        pure thinned
      let applied ← opened ``Cells.Selected.keep
      applied.give `family (cell.getArg! 4)
      applied.give `place (cell.getArg! 6)
      applied.give `statistic statistic
      applied.give `statistic' thinned
      applied.giveAt (applied.binders.size - 2) selected
      let equation ← instantiateMVars (← inferType applied.binders[applied.binders.size - 1]!)
      let renamed := equation.appFn!.appArg!
      let (ready, same) ← certifiedPhrase renamed
      unless ready == statistic || (← isDefEq ready statistic) do
        throwError "block end: a kept cell's statistic, over the cells kept, is{indentExpr ready}\nand was{indentExpr statistic}\n{← differing ready statistic}"
      applied.giveAt (applied.binders.size - 1) (← match same with
        | some proof => pure proof
        | none => mkEqRefl renamed)
      selected ← applied.proof
      if sameTail then
        keptDefined ← mkAppOptM ``DerivRules.cellsDefined_of_selected_keep_same
          #[some residualContext, some ty, some (cell.getArg! 3), some (cell.getArg! 5), none,
            some (cell.getArg! 4), some (cell.getArg! 6), some (cell.getArg! 7), none, none,
            some keptDefined]
      else
        let tac ← if thinned.isAppOf ``Phrase.var then `(tactic| exact Safe.var _) else `(tactic| value_safe)
        keptDefined ← applyNamed ``DerivRules.cellsDefined_of_selected_keep
          [(`family, cell.getArg! 4), (`place, cell.getArg! 6), (`statistic, statistic),
           (`statistic', thinned), (`inner, keptDefined)] [(`statSafe, tac)] (some 14)
      kept := mkApp4 (mkConst ``RePPL.Inference.Marginal.Frame.Thin.keep) ty (literalContext inner)
        (literalContext outer) kept
      inner := #[ty] ++ inner
    else
      let applied ← opened ``Cells.Selected.drop
      applied.give `cell cell
      applied.giveAt (applied.binders.size - 1) selected
      selected ← applied.proof
      keptDefined ← mkAppOptM ``DerivRules.cellsDefined_of_selected_drop
        #[some residualContext, some ty, none, none, some cell, none, none, some keptDefined]
      kept := mkApp4 (mkConst ``RePPL.Inference.Marginal.Frame.Thin.drop) ty (literalContext inner)
        (literalContext outer) kept
    outer := #[ty] ++ outer
  let capturedValues ← assignment residual captured
  let body ← assignment target bodies
  let packing ← mkAppM ``packing #[kept, capturedValues, residualBase]
  let mut each ← applyNamed ``RePPL.Inference.Marginal.Frame.Close.Through.each_nil [(`σ, packing)]
  for offset in [0:bodies.size] do
    let index := bodies.size - 1 - offset
    let filled ← mkAppM ``Phrase.subst #[bodies[index]!, packing]
    let (ready, same) ← certifiedPhrase filled
    unless ready == keptValues[index]! || (← isDefEq ready keptValues[index]!) do
      throwError "block end: a body with its holes filled is{indentExpr ready}\nand the frame read{indentExpr keptValues[index]!}\n{← differing ready keptValues[index]!}"
    let same ← match same with
      | some proof => pure proof
      | none => mkEqRefl filled
    each ← mkAppM ``RePPL.Inference.Marginal.Frame.Close.Through.each_cons
      #[← mkAppM ``RePPL.Inference.Marginal.Frame.Close.Through.ofEq #[same], each]
  let definedTy ← mkAppM ``Frame.Defined #[frame]
  let captures := mkLambda `defined .default definedTy each
  let keptSafe ← withLocalDeclD `defined definedTy fun defined => do
    mkLambdaFVars #[defined] (mkApp keptDefined (← mkAppM ``Frame.Defined.cells #[defined]))
  return (kept, selected, keptSafe, capturedValues, body, captures)

open Lean Elab Tactic in
/-- **A block's end.** From the last statement's judgment, the judgment at the
block's bases. -/
meta def blockEnd (sourceBase residualBase : Expr) (leaf : Derived) : TacticM Derived := do
  let (kept, selected, keptSafe, capturedValues, body, captures) ←
    prepareClose sourceBase residualBase leaf.after
  let safe ← `(tactic| (intro _; each_safe))
  let proof ← applyNamed ``DerivRules.closeAt
    [(`sourceBase, sourceBase), (`residualBase, residualBase), (`leaf, leaf.proof), (`kept, kept),
      (`selected, selected), (`keptSafe, keptSafe), (`captured, capturedValues), (`body, body),
      (`captures, captures)]
    [(`capturedSafe, safe), (`bodySafe, safe)]
  concluded proof

open Lean Elab Tactic in
/-- Settle a drawn stored cell at the head of a block and close the block at `(sourceBase, residualBase)`. -/
meta def settleEnd (cellFamily placeExpr cellLabel sourceBase residualBase : Expr) (leaf : Derived) :
    TacticM Derived := do
  let heldRaw ← mkAppM ``Store.Frame.hold #[cellFamily, ← mkAppM ``Var.tail #[← mkAppOptM ``Var.head #[none, none]], leaf.after]
  let (heldFrame, _) ← normalFrame heldRaw
  let consResidual ← mkAppM ``Suffix.cons #[residualBase]
  let (kept, selected, keptSafe, capturedValues, body, captures) ←
    prepareClose sourceBase consResidual heldFrame
  let applied ← opened ``DerivRules.settleAt
  applied.give `F cellFamily
  applied.give `place placeExpr
  applied.give `cell cellLabel
  applied.give `sourceBase sourceBase
  applied.give `residualBase residualBase
  applied.give `leaf leaf.proof
  let safe ← `(tactic| (intro _; each_safe))
  applied.give `kept kept
  let selectedGoal := (← applied.binder `selected).mvarId!
  let selectedGoalTy ← instantiateMVars (← selectedGoal.getType)
  if ← isDefEq (← inferType selected) selectedGoalTy then
    selectedGoal.assign selected
  else
    let rem ← Lean.Elab.Tactic.run selectedGoal (evalTactic (← `(tactic| selection_search)))
    unless rem.isEmpty do
      throwError "settleEnd: could not close selected"
  let keptSafeGoal := (← applied.binder `keptSafe).mvarId!
  let keptSafeGoalTy ← instantiateMVars (← keptSafeGoal.getType)
  if ← isDefEq (← inferType keptSafe) keptSafeGoalTy then
    keptSafeGoal.assign keptSafe
  else
    let rem ← Lean.Elab.Tactic.run keptSafeGoal (evalTactic (← `(tactic| (intro _; cells_defined))))
    unless rem.isEmpty do
      throwError "settleEnd: could not close keptSafe"
  applied.give `captured capturedValues
  applied.give `body body
  applied.close `capturedSafe safe
  applied.close `bodySafe safe
  let capturesGoal := (← applied.binder `captures).mvarId!
  let capturesGoalTy ← instantiateMVars (← capturesGoal.getType)
  if ← isDefEq (← inferType captures) capturesGoalTy then
    capturesGoal.assign captures
  else
    let rem ← Lean.Elab.Tactic.run capturesGoal (evalTactic (← `(tactic| (intro _; through_value))))
    unless rem.isEmpty do
      throwError "settleEnd: could not close captures"
  concluded (← applied.proof)

/-- One rule of a plan, its cells named by their positions in the frame it is
applied at. `draw`, `front` and `store` move the rest of a block to another
frame; each other rule derives one statement. -/
inductive Rule where
  | pass
  | alias
  | defer
  | extend
  | absorb
  | absorbStored
  | draw (index : Nat)
  | front (index : Nat)
  | store
  | network (count : Nat)
  | grow (count : Nat)
  | absorbRow (count : Nat)
  | newest (keep drop : Nat)

/-- A plan in the program's shape: the rules of one statement, the last of
which derives it; a lifted computation; a statement and the rest of its block;
a nested block; a loop's start and its turn, each a block; a branch's arms,
each a block. -/
inductive Script where
  | steps (rules : List Rule)
  | lift (body : Script)
  | seq (first rest : Script)
  | block (body : Script)
  | loop (initial turn : Script)
  | branch (left right : Script)
  deriving Inhabited

/-- The first rule of a statement that has more than one, which moves the
block, and the statement without it. -/
meta def Script.moves : Script → Option (Rule × Script)
  | .steps (rule :: next :: more) => some (rule, .steps (next :: more))
  | _ => none

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- A rule that moves a block, applied. -/
meta def move (place : Place) (sourceBase residualBase frame source : Expr) : Rule → TacticM Moved
  | .draw index => do
      let latents ← contextTypes (frame.getArg! 2)
      moved ``Deriv.forceAt `forced place sourceBase residualBase frame source
        [(`index, literalVariable latents index)] [(`forcing, ← `(tactic| forced_cells))]
  | .front index => do
      let latents ← contextTypes (frame.getArg! 2)
      moved ``Deriv.front `inner place sourceBase residualBase frame source
        [(`index, literalVariable latents index)] [(`fronted, ← `(tactic| fronted_cells))]
  | .store => do
      let stored ← buildStoredAt 0
      moved ``Deriv.store `inner place sourceBase residualBase frame source
        [] [(`stored, stored)]
  | _ => throwError "a rule that derives a statement moves no block"

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- Apply `DerivRules.absorbFamily` or `DerivRules.absorbStore` at cell position `pos`. -/
meta def applyAbsorbAt (known : Facts.Facts) (place : Place) (frame source : Expr)
    (pos : Nat) (anyWeight : Bool) : TacticM Derived := do
  let (_, exposed, _) ← sourceForm source
  unless headed exposed "score" 2 do
    throwError "absorb: statement is not a score{indentExpr exposed}"
  let weight := exposed.appArg!
  let (residualContext, _) ← frameContexts frame
  let latentsExpr := frame.getArg! 2
  let latents ← contextTypes latentsExpr
  let indexExpr := literalVariable latents pos
  let (scoresProof, absorbsProof, isStored) ← applyScoreFact known frame weight pos anyWeight
  let scoresTy ← instantiateMVars (← inferType scoresProof)
  let observed := scoresTy.getAppArgs[scoresTy.getAppNumArgs - 1]!
  let some (observation, observesProof) ← dropFrontProof latentsExpr residualContext observed
    | throwError "absorb: observation reads a cell{indentExpr observed}"
  let rule := if isStored then ``DerivRules.absorbStore else ``DerivRules.absorbFamily
  let rebaseTac ← buildRebase pos
  leaf rule place frame exposed
    [(`reads, ← `(tactic| first | rfl | computed_rfl)),
      (`observationSafe, ← `(tactic| value_safe)),
      (`rebase, rebaseTac)]
    [(`index, indexExpr), (`scores, scoresProof), (`observation, observation),
      (`observes, observesProof), (`absorbs, absorbsProof)]

open Lean Elab Tactic in
/-- A rule that derives a statement, applied at a place and a normal frame. -/
meta def statement (known : Facts.Facts) (place : Place) (frame source : Expr) : Rule → TacticM Derived
  | .pass => do
      let some (_, reads) ← readThrough frame source
        | throwError "pass: the statement reads a cell{indentExpr source}"
      let safe ← `(tactic| safe)
      leaf ``Deriv.pass place frame source [(`sourceSafe, safe), (`residualSafe, safe)] [(`reads, reads)]
  | .alias => do
      leaf ``Deriv.alias place frame source [(`valueSafe, ← `(tactic| value_safe))]
  | .defer => do
      let draws ← applyDrawFact known frame source true
      leaf ``Deriv.defer place frame source [] [(`draws, draws)]
  | .extend => do
      let (chains, flips) ← applyChainFact known frame source
      leaf ``Deriv.extend place frame source [] [(`chains, chains), (`flips, flips)]
  | .absorb => absorbed
  | .absorbStored => absorbed
  | _ => throwError "a rule that moves a block derives no statement"
where
  absorbed : TacticM Derived := do
    let latents ← RePPL.Ch.Surface.Strengthen.contextTypes (frame.getArg! 2)
    for pos in [0:latents.size] do
      let saved ← saveState
      try return ← applyAbsorbAt known place frame source pos false
      catch _ => saved.restore
    for pos in [0:latents.size] do
      let saved ← saveState
      try return ← applyAbsorbAt known place frame source pos true
      catch _ => saved.restore
    throwError "absorb: no cell absorbs{indentExpr source}"

/-- The values of reads listed one by one, the newest first. -/
meta partial def listed (reads : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  if reads.isAppOf ``Reads.cons then listed reads.appArg! (found.push reads.appFn!.appArg!)
  else if reads.isAppOf ``Reads.nil then return found
  else throwError "join: an arm's reads are not listed one by one{indentExpr reads}"

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- Two values, one over each arm of a branch, joined over the tag: one value
where neither reads its arm's result and they are the same, and otherwise the
two chosen by the tag. `latents` are the cells both are over. -/
meta def joinedValue (latents : Array Expr) (left right first second : Expr) : TacticM Expr := do
  let beside (value : Expr) : MetaM (Option Expr) := do
    let types ← contextTypes ((← whnfR (← inferType value)).getArg! 0)
    let kept := (Array.range types.size).filter (· != latents.size)
    return (← dropsCertificate? (thinTo types kept) value).map (·.1)
  let plain ← match ← beside first, ← beside second with
    | some one, some other => pure (if one == other then some one else none)
    | _, _ => pure none
  match plain with
  | some value =>
      applyNamed ``Join.Joins.plain
        [(`L, literalContext latents), (`B₁, left), (`B₂, right), (`value, value)]
        [(`safe, ← `(tactic| value_safe))]
  | none =>
      applyNamed ``Join.Joins.tagged
        [(`L, literalContext latents), (`first, first), (`second, second)]

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- The cells of two arms joined over the tag, place by place. -/
meta def joinedCells (left right base : Expr) (first second : Array Expr) : TacticM Expr := do
  let mut proof ← applyNamed ``Join.Cells.Joins.nil [(`B₁, left), (`B₂, right), (`Δ, base)]
  for offset in [0:first.size] do
    let index := first.size - 1 - offset
    let one := first[index]!
    let other := second[index]!
    unless one.getArg! 4 == other.getArg! 4 && one.getArg! 7 == other.getArg! 7 do
      throwError "join: the arms leave cell {index} of different families or statistics"
    let place ← joinedValue #[] left right (one.getArg! 6) (other.getArg! 6)
    let applied ← opened ``Join.Cells.Joins.cons
    applied.give `stat (one.getArg! 3)
    applied.give `family (one.getArg! 4)
    applied.give `statistic (one.getArg! 7)
    applied.giveAt (applied.binders.size - 2) place
    applied.giveAt (applied.binders.size - 1) proof
    proof ← applied.proof
  return proof

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- The reads of two arms joined over the tag, variable by variable. -/
meta def joinedReads (latents : Array Expr) (left right base : Expr) (first second : Array Expr) :
    TacticM Expr := do
  let mut proof ← applyNamed ``joins_nil
    [(`L, literalContext latents), (`B₁, left), (`B₂, right), (`Δ, base)] [] (some 4)
  for offset in [0:first.size] do
    let index := first.size - 1 - offset
    let head ← joinedValue latents left right first[index]! second[index]!
    let last := (← opened ``joins_cons).names.idxOf `rest
    proof ← applyNamed ``joins_cons [(`head, head), (`rest, proof)] [] (some (last + 1))
  return proof

open Lean Elab Tactic in
mutual

/-- A statement or a nested block derived at a place and a normal frame, by its
script. -/
meta partial def node (known : Facts.Facts) (place : Place) (frame source : Expr) : Script → TacticM Derived
  | .steps [rule] => statement known place frame source rule
  | .steps rules => throwError "a statement takes one rule after its moves, not {rules.length}"
  | .lift body => do
      let (_, exposed, _) ← sourceForm source
      unless headed exposed "lift" 3 do
        throwError "the plan lifts what is not a lift{indentExpr source}"
      let (residualContext, sourceContext) ← frameContexts frame
      let applied ← opened ``Deriv.lift
      applied.before place frame exposed
      applied.bases (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext])
      let inner ← applied.premise `inner frame
      let derived ← node known inner.place frame inner.source body
      inner.fill derived
      return { derived with proof := ← applied.proof }
  | .block body => do
      let (residualContext, sourceContext) ← frameContexts frame
      sequence known place (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext]) frame source body
  | .seq first rest => node known place frame source (.block (.seq first rest))
  | .branch left right => do
      let (_, exposed, _) ← sourceForm source
      unless headed exposed "sumCases" 8 do
        throwError "the plan branches where the program does not{indentExpr source}"
      let (residualContext, sourceContext) ← frameContexts frame
      let applied ← opened ``Deriv.join
      applied.before place frame exposed
      applied.bases (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext])
      let some (_, translates) ← readThrough frame (exposed.getArg! 5)
        | throwError "branch: what it examines reads a cell{indentExpr (exposed.getArg! 5)}"
      applied.give `translates translates
      let arm (name : Name) (script : Script) : TacticM Derived := do
        let premise ← applied.premise name
        let body := match script with
          | .block body => body
          | other => other
        let derived ← sequence known premise.place premise.sourceBase premise.residualBase premise.frame
          premise.source body
        premise.fill derived
        return derived
      let first ← arm `first left
      let second ← arm `second right
      let latents ← RePPL.Ch.Surface.Strengthen.contextTypes (first.after.getArg! 2)
      unless first.after.getArg! 2 == second.after.getArg! 2 do
        throwError "join: the arms leave different cells"
      let result (derived : Derived) : MetaM Expr := do
        return (← whnfD (← frameContexts derived.after).1).getArg! 1
      let cells ← joinedCells (← result first) (← result second) residualContext
        (cellList (first.after.getArg! 3)) (cellList (second.after.getArg! 3))
      let reads ← joinedReads latents (← result first) (← result second) residualContext
        (← listed (first.after.getArg! 4)) (← listed (second.after.getArg! 4))
      applied.give `joinsCells cells
      applied.give `joinsReads reads
      let safe ← `(tactic| value_safe)
      applied.close `vSafe safe
      applied.close `wSafe safe
      concluded (← applied.proof)
  | .loop initial turn => do
      let (_, exposed, _) ← sourceForm source
      unless headed exposed "foldM" 7 do
        throwError "the plan loops where the program does not{indentExpr source}"
      let applied ← opened ``Deriv.foldM
      applied.before place frame exposed
      let start ← applied.premise `start frame
      let begun ← node known start.place frame start.source initial
      start.fill begun
      let each ← applied.premise `each
      let body := match turn with
        | .block body => body
        | other => other
      each.fill (← sequence known each.place each.sourceBase each.residualBase each.frame each.source body)
      let some (_, reads) ← readThrough frame (exposed.getArg! 6)
        | throwError "loop: its rows read a cell{indentExpr (exposed.getArg! 6)}"
      applied.give `reads reads
      let safe ← `(tactic| safe)
      applied.close `rowsSafe safe
      applied.close `rowsSafe' safe
      return { begun with residual := ← applied.residual, proof := ← applied.proof }

/-- A block derived at a place, from a normal frame at its bases, by its
script. -/
meta partial def sequence (known : Facts.Facts) (place : Place)
    (sourceBase residualBase frame source : Expr) (script : Script) : TacticM Derived := do
  let head := match script with
    | .seq first _ => first
    | last => last
  match head.moves with
  | some (rule, head) =>
      let moved ← move place sourceBase residualBase frame source rule
      let rest := match script with
        | .seq _ rest => Script.seq head rest
        | _ => head
      moved.back (← sequence known moved.place moved.sourceBase moved.residualBase moved.frame source rest)
  | none =>
      let (_, exposed, _) ← sourceForm source
      match script with
      | .seq first rest =>
          unless headed exposed "bind" 7 do
            throwError "the plan has a statement more than the block{indentExpr source}"
          let applied ← opened ``Deriv.seq
          applied.before place frame exposed
          applied.bases sourceBase residualBase
          let one ← applied.premise `first frame
          let derived ← node known one.place frame one.source first
          one.fill derived
          let next ← applied.premise `second derived.after
          let rest ← sequence known next.place next.sourceBase next.residualBase derived.after next.source rest
          next.fill rest
          return { rest with residual := ← applied.residual, proof := ← applied.proof }
      | last => blockEnd sourceBase residualBase (← node known place frame source last)

end

/-! ## Direct interpretation of `Plan.Plan` -/

/-- Whether a `Plan.Step` moves a block before deriving its next statement. -/
meta def isBlockMove : Plan.Step Read.Payload → Bool
  | .front _ | .store _ | .restate _ | .draw _ _ | .forceKey _ _ _ => true
  | _ => false

/-- Peel leading block moves from a `Plan.Plan`, returning `(moves, remainingPlan)`. -/
meta def peelPlanMoves : Plan.Plan Read.Payload → Plan.Trace Read.Payload × Plan.Plan Read.Payload
  | .steps steps =>
      let pre := steps.takeWhile fun (s, _) => isBlockMove s
      let post := steps.drop pre.length
      (pre, .steps post)
  | .branch before left right =>
      if before.isEmpty then ([], .branch [] left right)
      else (before, .branch [] left right)
  | .loop site before initial turn => (before, .loop site [] initial turn)
  | other => ([], other)

/-- Peel post-statement `.draw` steps emitted after `.extend` on an undelayed binder. -/
meta def peelPostMoves : Plan.Plan Read.Payload → Plan.Plan Read.Payload × Plan.Trace Read.Payload
  | .steps steps =>
      let post := steps.reverse.takeWhile fun (step, _) => isBlockMove step
      let before := steps.take (steps.length - post.length)
      match before.getLast? with
      | some (.extend .., _) => (.steps before, post.reverse)
      | _ => (.steps steps, [])
  | .lift body =>
      let (body', post) := peelPostMoves body
      (.lift body', post)
  | other => (other, [])

/-- Prepend moves onto the front of a `Plan.Plan`. -/
meta partial def prependMoves (moves : Plan.Trace Read.Payload) : Plan.Plan Read.Payload → Plan.Plan Read.Payload
  | plan =>
      if moves.isEmpty then plan
      else match plan with
        | .steps steps => .steps (moves ++ steps)
        | .seq first rest => .seq (prependMoves moves first) rest
        | .branch before left right => .branch (moves ++ before) left right
        | .loop site before initial turn => .loop site (moves ++ before) initial turn
        | .lift body => .lift (prependMoves moves body)
        | .block body f c a => .block (prependMoves moves body) f c a
        | .enter callee body => .enter callee (prependMoves moves body)

/-- Splice trailing draws emitted by `Plan.closeSide` right before a block's final `alias` return. -/
meta partial def spliceTrailingDraws? :
    Plan.Plan Read.Payload → Plan.Trace Read.Payload → Option (Plan.Plan Read.Payload)
  | .steps steps, draws =>
      match steps.reverse with
      | (.alias, afterAlias) :: revBefore =>
          let pre := revBefore.reverse
          match draws.reverse with
          | (.readHeld _ _, _) :: _ => some (.steps (pre ++ draws))
          | _ => some (.steps (pre ++ draws ++ [(.alias, afterAlias)]))
      | _ => none
  | .lift body, draws => (spliceTrailingDraws? body draws).map .lift
  | .seq first rest, draws => (spliceTrailingDraws? rest draws).map (.seq first)
  | _, _ => none

/-- Look up the current position of `cell` in `place.labels`. -/
meta def cellPosition (place : Place) (cell : CellId) : MetaM Nat := do
  let live ← decodeCellIds place.labels
  match live.idxOf? cell with
  | some pos => return pos
  | none =>
      throwError "interpret: cell {PlanView.site cell} not in live labels {live.map PlanView.site}"

/-- Whether the cell at position `pos` in `frame` is a stored cell (`CellFamily.store`). -/
meta def isStoredCellAt (frame : Expr) (pos : Nat) : MetaM (Option (Expr × Expr)) := do
  let cells := cellList (frame.getArg! 3)
  let some cell := cells[pos]? | return none
  let some (cf, isStored, _) ← unpackCellFamily (cell.getArg! 4) | return none
  if isStored then return some (cf, cell.getArg! 6) else return none

/-- Extract `(cellExpr, othersLabels)` at the head of a literal `List CellId`. -/
meta def headLabelExpr (labels : Expr) : MetaM Expr := do
  let labels ← whnf labels
  if labels.isAppOfArity ``List.cons 3 then return labels.appFn!.appArg!
  throwError "interpret: expected non-empty labels{indentExpr labels}"

/-- Find the statement expression at the head of a block (for `forceKey` key inspection). -/
meta def headStatementSource (source : Expr) : MetaM Expr := do
  let (_, exposed, _) ← sourceForm source
  if headed exposed "bind" 7 then return exposed.getArg! 5
  return exposed

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- Apply a single non-stored block move from `Plan.Step`. -/
meta def moveStep (outer : Option Nat) (place : Place) (sourceBase residualBase frame source : Expr) :
    Plan.Step Read.Payload → TacticM Moved
  | .front cell => do
      let pos ← cellPosition place cell
      if pos == 0 then
        return { place, frame, sourceBase, residualBase, back := pure }
      let latents ← contextTypes (frame.getArg! 2)
      moved ``Deriv.front `inner place sourceBase residualBase frame source
        [(`index, literalVariable latents pos)] [(`fronted, ← `(tactic| fronted_cells))]
  | .store cell => do
      let pos ← cellPosition place cell
      let storedTac ← buildStoredAt pos
      moved ``Deriv.store `inner place sourceBase residualBase frame source
        [] [(`stored, storedTac)]
  | .restate cell => do
      let pos ← cellPosition place cell
      let mut proof ← `(Cells.Alike.cons (Emission.Emission.rooted _ _) (Cells.Alike.refl _))
      for _ in [0:pos] do
        proof ← `(Cells.Alike.cons (Cell.Alike.refl _) $proof)
      moved ``Deriv.alike `inner place sourceBase residualBase frame source
        [] [(`alike, ← `(tactic| exact $proof))]
  | .draw cell reported => do
      let pos ← cellPosition place cell
      let (residualContext, sourceContext) ← frameContexts frame
      let latentsExpr := frame.getArg! 2
      let latents ← contextTypes latentsExpr
      let indexExpr := literalVariable latents pos
      if !reported then
        if let some outerSize := outer then
          let sourceTypes ← contextTypes sourceContext
          if outerSize ≤ sourceTypes.size then
            let inner := sourceTypes.size - outerSize
            if let some unread ← observing? (buildUnreadOutside residualContext latentsExpr indexExpr
                (frame.getArg! 4) inner) then
              return ← moved ``Deriv.forceAtBoundary `forced place sourceBase residualBase frame source
                [(`inner, mkNatLit inner), (`unread, unread), (`index, indexExpr)]
                [(`forcing, ← `(tactic| forced_cells))]
      moved ``Deriv.forceAt `forced place sourceBase residualBase frame source
        [(`index, indexExpr)] [(`forcing, ← `(tactic| forced_cells))]
  | .forceKey cell _ _ => do
      let pos ← cellPosition place cell
      if pos != 0 then
        throwError "forceKey: expected table cell {PlanView.site cell} at head, found at {pos}"
      let cells := cellList (frame.getArg! 3)
      let headCell := cells[0]!
      let some (_, _, some (keyType, valueEvidence, innerCF)) ← unpackCellFamily (headCell.getArg! 4)
        | throwError "forceKey: head cell is not a table"
      let held ← heldKeys (headCell.getArg! 6)
      let headSrc ← headStatementSource source
      let keys ← newestKeys frame headSrc
      let mut chosen : Option Expr := none
      for (_, key) in keys do
        if chosen.isNone then
          let already ← held.anyM fun h => isDefEq h key
          unless already do chosen := some key
      let some keyExpr := chosen
        | throwError "forceKey: no unheld residual key found in{indentExpr headSrc}"
      let applied ← opened ``Deriv.forceKey
      applied.before place frame source
      applied.bases sourceBase residualBase
      applied.give `keyType keyType
      applied.give `valueEvidence valueEvidence
      applied.give `F innerCF
      applied.give `key' keyExpr
      for binder in applied.binders do
        let mvar := binder.mvarId!
        if ← mvar.isAssigned then continue
        tryAssignClass mvar
      applied.close `keySafe (← `(tactic| value_safe))
      let premise ← applied.premise `forced
      return {
        place := premise.place, frame := premise.frame, sourceBase := premise.sourceBase
        residualBase := premise.residualBase
        back := fun derived => do
          premise.fill derived
          return { derived with residual := ← applied.residual, proof := ← applied.proof } }
  | other => throwError "interpret: not a block move: {PlanView.step {} other}"

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
/-- Derive a `Phrase.ret read` statement via `Deriv.readHeld`. -/
meta def applyReadHeld (place : Place) (frame source : Expr) : TacticM Derived := do
  let (_, exposed, _) ← sourceForm source
  unless headed exposed "ret" 3 do
    throwError "readHeld: statement is not a return{indentExpr exposed}"
  let read := exposed.appArg!
  let keys ← newestKeys frame exposed
  let some (at_, _) := keys[0]?
    | throwError "readHeld: no table key read in{indentExpr exposed}"
  let cells := cellList (frame.getArg! 3)
  let headCell := cells[0]!
  let some (_, _, some (keyType, valueEvidence, innerCF)) ← unpackCellFamily (headCell.getArg! 4)
    | throwError "readHeld: head cell is not a table"
  let (residualContext, _) ← frameContexts frame
  let latentsExpr := frame.getArg! 2
  let readSubst ← mkAppM ``Phrase.subst #[read, ← mkAppM ``RePPL.Inference.Marginal.Frame.Reads.subst #[frame.getArg! 4]]
  let (readNorm, _) ← certifiedPhrase readSubst
  let latents ← contextTypes latentsExpr
  let appTarget ← mkAppM ``Phrase.app
    #[variableValue (latents ++ (← contextTypes residualContext)) 0, at_]
  let (appNorm, _) ← certifiedPhrase appTarget
  let some (_, readsKeyProof) ← dropFrontProof latentsExpr residualContext at_
    | throwError "readHeld: key reads a cell{indentExpr at_}"
  let applied ← opened ``Deriv.readHeld
  applied.before place frame exposed
  applied.give `keyType keyType
  applied.give `valueEvidence valueEvidence
  applied.give `F innerCF
  applied.give `at_ at_
  for binder in applied.binders do
    let mvar := binder.mvarId!
    if ← mvar.isAssigned then continue
    tryAssignClass mvar
  if readNorm == appNorm then
    let valTy ← valueType read
    let fullCtx ← mkAppM ``List.append #[latentsExpr, residualContext]
    let body := mkApp3 (mkConst ``Phrase.var) (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Ty) valTy fullCtx)
      valTy (mkApp2 (mkConst ``Var.head) fullCtx valTy)
    applied.give `body body
  applied.close `reading (← `(tactic| first | rfl | computed_rfl))
  applied.give `readsKey readsKeyProof
  let safe ← `(tactic| value_safe)
  applied.close `placeSafe safe
  applied.close `keySafe safe
  applied.close `readSafe safe
  applied.close `bodySafe safe
  concluded (← applied.proof)

/-- Whether a trace consists solely of block-closing moves emitted by `Plan.closeSide`. -/
meta def isClosingDraws (steps : Plan.Trace Read.Payload) : Bool :=
  !steps.isEmpty && steps.all fun (s, _) =>
    match s with
    | .front _ | .restate _ | .draw _ _ | .forceKey _ _ _ | .readHeld _ _ => true
    | _ => false

open Lean Elab Tactic RePPL.Ch.Surface.Strengthen in
mutual

/-- Derive a score statement via `Deriv.absorbThrough` followed by its inner score trace. -/
meta partial def interpretAbsorbThrough (known : Facts.Facts) (outer : Option Nat) (place : Place)
    (frame source : Expr) (cell : CellId) (rest : Plan.Trace Read.Payload) : TacticM Derived := do
  let (_, exposed, _) ← sourceForm source
  unless headed exposed "score" 2 do
    throwError "absorbThrough: statement is not a score{indentExpr exposed}"
  let weight := exposed.appArg!
  let pos ← cellPosition place cell
  let latentsExpr := frame.getArg! 2
  let latents ← contextTypes latentsExpr
  let indexExpr := literalVariable latents pos
  let (scoresProof, absorbsProof, _) ← applyScoreFact known frame weight pos false
  let applied ← opened ``Deriv.absorbThrough
  applied.before place frame exposed
  applied.give `index indexExpr
  applied.give `scores scoresProof
  applied.close `readsAt (← `(tactic| first | rfl | computed_rfl))
  applied.close `fronted (← `(tactic| fronted_cells))
  applied.close `cell (← `(tactic| rfl))
  let observesGoal := (← applied.binder `observes).mvarId!
  let observesTy ← instantiateMVars (← observesGoal.getType)
  let some (_, lhs, _) := observesTy.eq? | throwError "absorbThrough: unexpected observes type"
  let obsRenamed := lhs.getArg! 2
  let obsRenamedTy ← whnfR (← inferType obsRenamed)
  let fullCtxTypes ← contextTypes (obsRenamedTy.getArg! 0)
  let headTy := fullCtxTypes[0]!
  let tailCtx := literalContext (fullCtxTypes.extract 1)
  let some (behind, observesProof) ← dropHeadProof headTy tailCtx obsRenamed
    | throwError "absorbThrough: observation still reads the absorbed cell{indentExpr obsRenamed}"
  applied.give `behind behind
  applied.give `observes observesProof
  applied.close `behindSafe (← `(tactic| value_safe))
  applied.give `absorbs absorbsProof
  let innerPremise ← applied.premise `inner
  let innerDerived ← interpretInnerScore known outer innerPremise.place innerPremise.sourceBase
    innerPremise.residualBase innerPremise.frame innerPremise.source rest
  innerPremise.fill innerDerived
  concluded (← applied.proof)

/-- Derive the inner `Phrase.score (.var .head)` premise of `Deriv.absorbThrough` (at `sourceBase = .cons .refl`). -/
meta partial def interpretInnerScore (known : Facts.Facts) (outer : Option Nat) (place : Place)
    (sourceBase residualBase frame source : Expr) (steps : Plan.Trace Read.Payload) : TacticM Derived := do
  let hasForce := steps.any fun (s, _) => match s with | .draw _ _ | .forceKey _ _ _ => true | _ => false
  if hasForce then
    interpretBlock known outer place sourceBase residualBase frame source (.steps steps)
  else
    let applied ← opened ``Deriv.dropSource
    applied.before place frame source
    applied.bases sourceBase residualBase
    let inner ← applied.premise `inner frame
    let derived ← interpretLeafSteps known outer inner.place frame inner.source steps
    inner.fill derived
    concluded (← applied.proof)

/-- Derive a single statement at `.refl .refl` from a `Plan.Trace` with no block-moving forces. -/
meta partial def interpretLeafSteps (known : Facts.Facts) (outer : Option Nat) (place : Place)
    (frame source : Expr) (steps : Plan.Trace Read.Payload) : TacticM Derived := do
  match steps with
  | [] => throwError "interpret: empty step trace for statement{indentExpr source}"
  | (step, _) :: rest =>
      match step with
      | .front _ | .restate _ =>
          let (residualContext, sourceContext) ← frameContexts frame
          let refSrc ← mkAppOptM ``Suffix.refl #[some sourceContext]
          let refRes ← mkAppOptM ``Suffix.refl #[some residualContext]
          let m ← moveStep outer place refSrc refRes frame source step
          m.back (← interpretLeafSteps known outer m.place m.frame source rest)
      | .store _ =>
          let (residualContext, sourceContext) ← frameContexts frame
          let refSrc ← mkAppOptM ``Suffix.refl #[some sourceContext]
          let refRes ← mkAppOptM ``Suffix.refl #[some residualContext]
          let m ← moveStep outer place refSrc refRes frame source step
          m.back (← interpretLeafSteps known outer m.place m.frame source rest)
      | .absorbThrough cell _ _ =>
          interpretAbsorbThrough known outer place frame source cell rest
      | .readHeld _ _ =>
          applyReadHeld place frame source
      | .alias =>
          let (_, exposed, _) ← sourceForm source
          leaf ``Deriv.alias place frame exposed [(`valueSafe, ← `(tactic| value_safe))]
      | .pass =>
          let (_, exposed, _) ← sourceForm source
          let some (_, reads) ← readThrough frame exposed
            | throwError "pass: the statement reads a cell{indentExpr exposed}"
          let safe ← `(tactic| safe)
          leaf ``Deriv.pass place frame exposed [(`sourceSafe, safe), (`residualSafe, safe)] [(`reads, reads)]
      | .defer _ _ =>
          let (_, exposed, _) ← sourceForm source
          let draws ← applyDrawFact known frame exposed true
          leaf ``Deriv.defer place frame exposed [] [(`draws, draws)]
      | .extend _ _ _ _ =>
          let (_, exposed, _) ← sourceForm source
          let (chains, flips) ← applyChainFact known frame exposed
          leaf ``Deriv.extend place frame exposed [] [(`chains, chains), (`flips, flips)]
      | .absorb cell _ reading? =>
          let pos ← cellPosition place cell
          applyAbsorbAt known place frame source pos reading?.isNone
      | other =>
          throwError "interpret: unexpected step in statement trace: {PlanView.step {} other}"

/-- Derive a node (statement, lift, nested block, branch, or loop) at `.refl .refl`. -/
meta partial def interpretNode (known : Facts.Facts) (outer : Option Nat) (place : Place)
    (frame source : Expr) : Plan.Plan Read.Payload → TacticM Derived
  | .steps steps => interpretLeafSteps known outer place frame source steps
  | .lift body => do
      let (_, exposed, _) ← sourceForm source
      unless headed exposed "lift" 3 do
        throwError "interpret: plan lifts what is not a lift{indentExpr exposed}"
      let (residualContext, sourceContext) ← frameContexts frame
      let applied ← opened ``Deriv.lift
      applied.before place frame exposed
      applied.bases (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext])
      let inner ← applied.premise `inner frame
      let derived ← interpretNode known outer inner.place frame inner.source body
      inner.fill derived
      return { derived with proof := ← applied.proof }
  | .enter _ body => do
      let (_, exposed, _) ← sourceForm source
      interpretNode known outer place frame exposed body
  | .block body _ _ _ => do
      let (residualContext, sourceContext) ← frameContexts frame
      interpretBlock known outer place (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext]) frame source body
  | .seq first rest => do
      let (residualContext, sourceContext) ← frameContexts frame
      interpretBlock known outer place (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext]) frame source (.seq first rest)
  | .branch before left right => do
      unless before.isEmpty do
        throwError "interpret: branch has unapplied moves before node"
      let (_, exposed, _) ← sourceForm source
      unless headed exposed "sumCases" 8 do
        throwError "interpret: plan branches where the program does not{indentExpr exposed}"
      let (residualContext, sourceContext) ← frameContexts frame
      let some (_, translates) ← readThrough frame (exposed.getArg! 5)
        | throwError "branch: what it examines reads a cell{indentExpr (exposed.getArg! 5)}"
      let applied ← opened ``Deriv.join
      applied.before place frame exposed
      applied.bases (← mkAppOptM ``Suffix.refl #[some sourceContext])
        (← mkAppOptM ``Suffix.refl #[some residualContext])
      applied.give `translates translates
      let arm (name : Name) (armPlan : Plan.Plan Read.Payload) : TacticM Derived := do
        let premise ← applied.premise name
        let derived ← interpretBlock known outer premise.place premise.sourceBase premise.residualBase
          premise.frame premise.source armPlan
        premise.fill derived
        return derived
      let first ← arm `first left
      let second ← arm `second right
      let latents ← contextTypes (first.after.getArg! 2)
      unless first.after.getArg! 2 == second.after.getArg! 2 do
        throwError "join: the arms leave different cells"
      let result (derived : Derived) : MetaM Expr := do
        return (← whnfD (← frameContexts derived.after).1).getArg! 1
      let cells ← joinedCells (← result first) (← result second) residualContext
        (cellList (first.after.getArg! 3)) (cellList (second.after.getArg! 3))
      let reads ← joinedReads latents (← result first) (← result second) residualContext
        (← listed (first.after.getArg! 4)) (← listed (second.after.getArg! 4))
      applied.give `joinsCells cells
      applied.give `joinsReads reads
      let safe ← `(tactic| value_safe)
      applied.close `vSafe safe
      applied.close `wSafe safe
      concluded (← applied.proof)
  | .loop _ before initial turn => do
      unless before.isEmpty do
        throwError "interpret: loop has unapplied moves before node"
      let (_, exposed, _) ← sourceForm source
      unless headed exposed "foldM" 7 do
        throwError "interpret: plan loops where the program does not{indentExpr exposed}"
      let (_, sourceContext) ← frameContexts frame
      let foldOuter := (← contextTypes sourceContext).size + 2
      let applied ← opened ``Deriv.foldM
      applied.before place frame exposed
      let start ← applied.premise `start frame
      let begun ← interpretNode known outer start.place frame start.source initial
      start.fill begun
      let each ← applied.premise `each
      let turnDerived ← interpretBlock known (some foldOuter) each.place each.sourceBase
        each.residualBase each.frame each.source turn
      each.fill turnDerived
      let some (_, reads) ← readThrough frame (exposed.getArg! 6)
        | throwError "loop: its rows read a cell{indentExpr (exposed.getArg! 6)}"
      applied.give `reads reads
      let safe ← `(tactic| safe)
      applied.close `rowsSafe safe
      applied.close `rowsSafe' safe
      return { begun with residual := ← applied.residual, proof := ← applied.proof }

/-- Derive a block at `(sourceBase, residualBase)` from a `Plan.Plan`. -/
meta partial def interpretBlock (known : Facts.Facts) (outer : Option Nat) (place : Place)
    (sourceBase residualBase frame source : Expr) (plan : Plan.Plan Read.Payload) : TacticM Derived := do
  match plan with
  | .block body _ _ _ =>
      interpretBlock known outer place sourceBase residualBase frame source body
  | .seq inner (.steps draws) =>
      if draws.isEmpty then
        interpretBlock known outer place sourceBase residualBase frame source inner
      else if isClosingDraws draws then
        match spliceTrailingDraws? inner draws with
        | some spliced =>
            interpretBlock known outer place sourceBase residualBase frame source spliced
        | none =>
            let applied ← opened ``Deriv.tail
            applied.before place frame source
            applied.bases sourceBase residualBase
            let firstPrem ← applied.premise `first frame
            let derived ← interpretNode known outer firstPrem.place frame firstPrem.source inner
            firstPrem.fill derived
            let secondPrem ← applied.premise `second derived.after
            let tailSteps : Plan.Trace Read.Payload :=
              match draws.reverse with
              | (.readHeld _ _, _) :: _ => draws
              | _ => draws ++ [(.alias, {})]
            let secondDerived ← interpretBlock known outer secondPrem.place secondPrem.sourceBase
              secondPrem.residualBase derived.after secondPrem.source (.steps tailSteps)
            secondPrem.fill secondDerived
            return { secondDerived with residual := ← applied.residual, proof := ← applied.proof }
      else
        let (moves, headRest) := peelPlanMoves inner
        match moves with
        | (firstMove, _) :: restMoves =>
            let nextHead := prependMoves restMoves headRest
            interpretMoved known outer place sourceBase residualBase frame source firstMove
              (.seq nextHead (.steps draws))
        | [] =>
            let (_, exposed, _) ← sourceForm source
            unless headed exposed "bind" 7 do
              throwError "interpret: plan has a statement more than the block{indentExpr exposed}"
            let (firstClean, postMoves) := peelPostMoves inner
            let restWithPost := prependMoves postMoves (.steps draws)
            let applied ← opened ``Deriv.seq
            applied.before place frame exposed
            applied.bases sourceBase residualBase
            let one ← applied.premise `first frame
            let derived ← interpretNode known outer one.place frame one.source firstClean
            one.fill derived
            let next ← applied.premise `second derived.after
            let restDerived ← interpretBlock known outer next.place next.sourceBase next.residualBase
              derived.after next.source restWithPost
            next.fill restDerived
            return { restDerived with residual := ← applied.residual, proof := ← applied.proof }
  | .lift body =>
      let (moves, stripped) := peelPlanMoves body
      match moves with
      | (firstMove, _) :: restMoves =>
          let bodyAfter := prependMoves restMoves stripped
          interpretMoved known outer place sourceBase residualBase frame source firstMove (.lift bodyAfter)
      | [] =>
        let (_, exposed, _) ← sourceForm source
        unless headed exposed "lift" 3 do
          throwError "interpret: plan lifts what is not a lift{indentExpr exposed}"
        let applied ← opened ``Deriv.lift
        applied.before place frame exposed
        applied.bases sourceBase residualBase
        let inner ← applied.premise `inner frame
        let derived ← interpretBlock known outer inner.place sourceBase residualBase frame inner.source body
        inner.fill derived
        return { derived with proof := ← applied.proof }
  | other =>
      let head := match other with
        | .seq first _ => first
        | last => last
      let (moves, headRest) := peelPlanMoves head
      match moves with
      | (firstMove, _) :: restMoves =>
          let nextHead := prependMoves restMoves headRest
          let nextPlan := match other with
            | .seq _ rest => Plan.Plan.seq nextHead rest
            | _ => nextHead
          interpretMoved known outer place sourceBase residualBase frame source firstMove nextPlan
      | [] =>
          let (_, exposed, _) ← sourceForm source
          match other with
          | .seq first rest =>
              unless headed exposed "bind" 7 do
                throwError "interpret: plan has a statement more than the block{indentExpr exposed}"
              let (firstClean, postMoves) := peelPostMoves first
              let restWithPost := prependMoves postMoves rest
              let applied ← opened ``Deriv.seq
              applied.before place frame exposed
              applied.bases sourceBase residualBase
              let one ← applied.premise `first frame
              let derived ← interpretNode known outer one.place frame one.source firstClean
              one.fill derived
              let next ← applied.premise `second derived.after
              let restDerived ← interpretBlock known outer next.place next.sourceBase next.residualBase
                derived.after next.source restWithPost
              next.fill restDerived
              return { restDerived with residual := ← applied.residual, proof := ← applied.proof }
          | last =>
              blockEnd sourceBase residualBase (← interpretNode known outer place frame exposed last)

/-- Execute one leading move (`firstMove`) on a block, handling stored-cell `settleAt` cleanly. -/
meta partial def interpretMoved (known : Facts.Facts) (outer : Option Nat) (place : Place)
    (sourceBase residualBase frame source : Expr) (firstMove : Plan.Step Read.Payload)
    (nextPlan : Plan.Plan Read.Payload) : TacticM Derived := do
  match firstMove with
  | .draw cell _ =>
      let pos ← cellPosition place cell
      if let some (cellFamily, placeExpr) ← isStoredCellAt frame pos then
        if pos > 0 then
          let m ← moveStep outer place sourceBase residualBase frame source (.front cell)
          return ← m.back (← interpretMoved known outer m.place m.sourceBase m.residualBase m.frame source
            firstMove nextPlan)
        let cellLabel ← headLabelExpr place.labels
        let (residualContext, sourceContext) ← frameContexts frame
        let refSrc ← mkAppOptM ``Suffix.refl #[some sourceContext]
        let refRes ← mkAppOptM ``Suffix.refl #[some residualContext]
        let latentsExpr := frame.getArg! 2
        let latents ← contextTypes latentsExpr
        let valTy := latents[0]!
        let restLatents := literalContext (latents.extract 1)
        let restCells := frame.getArg! 3 |>.appArg!
        let weakenedRest ← mkAppM ``Cells.weaken #[valTy, restCells]
        let forcedReads ← mkAppM ``ForceAt.Reads.forcedAt
          #[mkApp2 (mkConst ``Var.head) restLatents valTy, frame.getArg! 4]
        let innerFrameRaw ← mkAppM ``Frame.mk #[restLatents, weakenedRest, forcedReads]
        let (innerFrame, innerSame) ← normalFrame innerFrameRaw
        let othersLabels := (← whnf place.labels).appArg!
        let innerPlace : Place := { place with labels := ← literal othersLabels }
        let leafDerived ← interpretBlock known outer innerPlace refSrc refRes innerFrame source nextPlan
        let leafEntered := { leafDerived with proof := ← mkAppM ``Deriv.entry #[innerSame, leafDerived.proof] }
        return ← settleEnd cellFamily placeExpr cellLabel sourceBase residualBase leafEntered
      let m ← moveStep outer place sourceBase residualBase frame source firstMove
      m.back (← interpretBlock known outer m.place m.sourceBase m.residualBase m.frame source nextPlan)
  | _ =>
      let m ← moveStep outer place sourceBase residualBase frame source firstMove
      m.back (← interpretBlock known outer m.place m.sourceBase m.residualBase m.frame source nextPlan)

end

open Lean Elab Tactic in
/-- Unfold a top-level declaration to its `λCh` program body. -/
meta def unfoldProgram (source : Expr) : MetaM Expr := do
  let (_, exposed, _) ← sourceForm source
  return exposed

/-- Collect any reported early draws (`draw _ true` or `forceKey _ _ true`) in a plan. -/
meta partial def reportedDraws : Plan.Plan Read.Payload → List CellId
  | .steps trace => trace.filterMap fun
      | (.draw cell true, _) => some cell
      | (.forceKey cell _ true, _) => some cell
      | _ => none
  | .lift body | .enter _ body | .block body _ _ _ => reportedDraws body
  | .seq first rest => reportedDraws first ++ reportedDraws rest
  | .branch before left right =>
      reportedDraws (.steps before) ++ reportedDraws left ++ reportedDraws right
  | .loop _ before initial turn =>
      reportedDraws (.steps before) ++ reportedDraws initial ++ reportedDraws turn

open Lean Elab Tactic in
private meta def interpretScalar (source : Expr) (interpret : Place → Expr → TacticM Derived) :
    TacticM Unit := do
  let goal ← getMainGoal
  let context := (← whnfR (← inferType source)).getArg! 0
  let (frame, entered) ← normalFrame (← mkAppM ``Frame.same #[context])
  let place : Place :=
    { path := ← Term.elabTerm (← `(([] : Site))) none
      binder := ← Term.elabTerm (← `(([] : Site))) none
      labels := ← Term.elabTerm (← `(([] : List CellId))) none }
  let derived ← interpret place frame
  let whole ← mkAppM ``Deriv.entry #[entered, derived.proof]
  let collapsed ← applyNamed ``RePPL.Inference.Marginal.Frame.Collapsed.mk
    [(`derivation, ← mkAppM ``Deriv.sound #[whole])]
    [(`plain, ← `(tactic| plain_exhibit))]
  goal.assign collapsed
  replaceMainGoal []

open Lean Elab Tactic in
/-- Derive `Collapsed source` by interpreting a scalar `Plan.Plan`. -/
meta def interpretPlanTop (known : Facts.Facts) (source : Expr) (plan : Plan.Plan Read.Payload) :
    TacticM Unit :=
  interpretScalar source fun place frame => interpretNode known none place frame source plan

namespace Network

open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.CallFacts
open RePPL.Inference.Marginal.Frame.Extend
open RePPL.Inference.Marginal.Frame.Extend.Script
open RePPL.Inference.Marginal.Frame.Script
open RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.Step
open RePPL.Inference.Marginal.Linear.Script
open RePPL.Inference.Marginal.Distributions.GaussianVector (fitDraws growFit growFit_flips Rows Nodes spare
  spare_pure newestFit onto dropAt fitCell fitCell_absorbs fitRowsUpdate fitRowsUpdate_safe
  fitRowsUpdate_fst_eq fitRowsUpdate_snd_eq)
open RePPL.Inference.Marginal.Network (restates_row scores_row chains_fit rowsOf_single entryOf placeAt
  placeAt_safe placeAt_subst placeAt_subst_eq placeAt_rename_eq grown_entry kept_place kept_read
  kept_pair fronted fronted_safe same_of_newest_root stepped_pair dropped_place stepped_of_drops
  Reads.select dropThinToRenaming dropThin_var_refl_suffix dropThin_var_keep_suffix
  dropThin_var_drop_suffix J.thinSource J.letNewest realZero realOne
  realZero_safe realOne_safe basisRow basisRow_safe SumEq NegEq SubEq MulEq RowsAdd RowsNeg RowsSub
  RowsScale ResidualOf rowAt_const rowAt_place rowAt_add rowAt_sub rowAt_mul_left rowAt_mul_right
  rowAt_neg domainLeAll rowAt_mul_left_dom rowAt_mul_right_dom)
open RePPL.Inference.Marginal.Network.Direct (UnpackTerm popReal)
open RePPL.Inference.Marginal.Frame.Settle (reduceVar)
open RePPL.Inference.Marginal.Frame.Forward (Stepped)
open RePPL.Inference.Marginal.Frame.Tactic
open RePPL.Inference.Marginal.Frame.Leaves RePPL.Inference.Marginal.Frame.Loop RePPL.Inference.Marginal.Frame.State
open RePPL.Inference.Marginal.Marginalize

open Lean Meta Elab Tactic

/-- The shape of a loop's state: a real at each leaf. -/
meta inductive Shape where
  | leaf
  | pair (first second : Shape)

meta def Shape.size : Shape → Nat
  | .leaf => 1
  | .pair first second => first.size + second.size

meta partial def shapeOf (ty : Expr) : MetaM Shape := do
  let ty ← whnf ty
  if ty.isAppOfArity ``Ty.product 2 then
    return .pair (← shapeOf (ty.getArg! 0)) (← shapeOf (ty.getArg! 1))
  else if ty.isAppOf ``Ty.real then return .leaf
  else throwError "marginalize: a joint state holds reals, and this part of it is{indentExpr ty}"

private meta partial def proveSafe : TacticM Unit := do
  let goal :: rest ← getGoals | throwNoGoalsToBeSolved
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.isAppOf ``Safe && target.isApp && target.appFn!.isApp then
    let val := (← whnfR target.appFn!.appArg!).consumeMData
    let fn := val.getAppFn
    let tryApply (c : Name) : TacticM Bool := do
      let saved ← saveState
      try
        let gs ← goal.apply (mkConst c)
        for g in gs do
          setGoals [g]
          proveSafe
        setGoals rest
        return true
      catch _ =>
        restoreState saved
        return false
    if fn.isConstOf ``placeAt then
      if ← tryApply ``placeAt_safe then return
    else if fn.isConstOf ``Phrase.var then
      if ← tryApply ``Safe.var then return
    else if fn.isConstOf ``Phrase.unit then
      if ← tryApply ``Safe.unit then return
    else if fn.isConstOf ``Phrase.literal then
      if ← tryApply ``Safe.literal then return
    else if fn.isConstOf ``Phrase.listNil then
      if ← tryApply ``Safe.listNil then return
    else if fn.isConstOf ``spare then
      let saved ← saveState
      try
        setGoals [goal]
        evalTactic (← `(tactic| exact Safe.of_pure (spare_pure _) _))
        setGoals rest
        return
      catch _ =>
        restoreState saved
    else if fn.isConstOf ``Phrase.pair then
      if ← tryApply ``Safe.pair then return
    else if fn.isConstOf ``Phrase.projectFirst then
      if ← tryApply ``Safe.projectFirst then return
    else if fn.isConstOf ``Phrase.projectSecond then
      if ← tryApply ``Safe.projectSecond then return
    else if fn.isConstOf ``Phrase.listCons then
      if ← tryApply ``Safe.listCons then return
    else if fn.isConstOf ``Phrase.unary then
      if ← tryApply ``Safe.unary then return
    else if fn.isConstOf ``Phrase.binary then
      if ← tryApply ``Safe.binary then return
  setGoals [goal]
  evalTactic (← `(tactic| first | exact Safe.of_pure computed_rfl% _ | safe))
  setGoals rest

private meta partial def proveJointDefined : TacticM Unit := do
  let goal :: rest ← getGoals | throwNoGoalsToBeSolved
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  if target.isAppOf ``Frame.Defined then
    let [gCells, gReads] ← goal.apply (mkConst ``Frame.Defined.mk)
      | throwError "joint_defined: unexpected Frame.Defined subgoals"
    setGoals [gCells]; proveJointDefined
    setGoals [gReads]; proveJointDefined
    setGoals rest
  else if target.isAppOf ``Cells.Defined && target.getAppNumArgs == 3 then
    let cells ← whnf (target.getArg! 2)
    if cells.isAppOf ``Cells.cons then
      let [gPlace, gStat, gRest] ← goal.apply (mkConst ``Cells.Defined.cons)
        | throwError "joint_defined: unexpected Cells.Defined.cons subgoals"
      setGoals [gPlace]; proveSafe
      setGoals [gStat]; proveSafe
      setGoals [gRest]; proveJointDefined
      setGoals rest
    else
      setGoals [goal]
      evalTactic (← `(tactic| exact trivial))
      setGoals rest
  else if target.isAppOf ``Reads.Defined && target.getAppNumArgs == 4 then
    let reads ← whnf (target.getArg! 3)
    if reads.isAppOf ``Reads.cons then
      let [gVal, gRest] ← goal.apply (mkConst ``Reads.Defined.cons)
        | throwError "joint_defined: unexpected Reads.Defined.cons subgoals"
      setGoals [gVal]; proveSafe
      setGoals [gRest]; proveJointDefined
      setGoals rest
    else
      setGoals [goal]
      evalTactic (← `(tactic| exact trivial))
      setGoals rest
  else
    proveSafe

/-- A pure value is safe, head-dispatching on structural network and core phrase
constructors before falling back to kernel purity deciding so `placeAt` is never
unfolded into `placeFn`. -/
syntax (name := pureSafeTactic) "pure_safe" : tactic

@[tactic pureSafeTactic] meta def evalPureSafe : Tactic := fun _ => proveSafe

/-- A frame of pure places, statistics and reads is defined. -/
syntax (name := jointDefinedTactic) "joint_defined" : tactic

@[tactic jointDefinedTactic] meta def evalJointDefined : Tactic := fun _ => proveJointDefined

private meta def isRealZeroExpr (delta e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``realZero 1 then return true
  if e.isAppOfArity ``Phrase.literal 4 then
    isDefEq e (mkApp (mkConst ``realZero) delta)
  else return false

private meta def isRealOneExpr (delta e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  if e.isAppOfArity ``realOne 1 then return true
  if e.isAppOfArity ``Phrase.literal 4 then
    isDefEq e (mkApp (mkConst ``realOne) delta)
  else return false

private meta def buildSumEq (delta a sA b sB : Expr) : MetaM (Expr × Expr × Expr) := do
  if ← isRealZeroExpr delta a then
    let pf := mkAppN (mkConst ``SumEq.zero_left) #[delta, b, sB]
    return (b, sB, pf)
  if ← isRealZeroExpr delta b then
    let pf := mkAppN (mkConst ``SumEq.zero_right) #[delta, a, sA]
    return (a, sA, pf)
  let someAll := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Domain) (mkConst ``Domain.all)
  let c := mkAppN (mkConst ``Phrase.binary)
    #[delta, mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkAppN (mkConst ``BinaryOp.add)
        #[mkConst ``Domain.all, mkConst ``Domain.all, mkConst ``Domain.all, ← mkEqRefl someAll],
      a, b]
  let pf := mkAppN (mkConst ``SumEq.add_val) #[delta, a, b, sA, sB]
  let sC := mkAppN (mkConst ``SumEq.cSafe) #[delta, a, b, c, pf]
  return (c, sC, pf)

private meta def buildNegEq (delta a sA : Expr) : MetaM (Expr × Expr × Expr) := do
  if ← isRealZeroExpr delta a then
    let z := mkApp (mkConst ``realZero) delta
    let pf := mkApp (mkConst ``NegEq.zero_val) delta
    return (z, mkApp (mkConst ``realZero_safe) delta, pf)
  let c := mkAppN (mkConst ``Phrase.unary)
    #[delta, mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all), mkConst ``UnaryOp.neg, a]
  let pf := mkAppN (mkConst ``NegEq.neg_val) #[delta, a, sA]
  let sC := mkAppN (mkConst ``NegEq.cSafe) #[delta, a, c, pf]
  return (c, sC, pf)

private meta def buildSubEq (delta a sA b sB : Expr) : MetaM (Expr × Expr × Expr) := do
  if ← isRealZeroExpr delta b then
    let pf := mkAppN (mkConst ``SubEq.zero_right) #[delta, a, sA]
    return (a, sA, pf)
  if ← isRealZeroExpr delta a then
    let (c, sC, hNeg) ← buildNegEq delta b sB
    let pf := mkAppN (mkConst ``SubEq.zero_left) #[delta, b, c, hNeg]
    return (c, sC, pf)
  let c := mkAppN (mkConst ``Phrase.binary)
    #[delta, mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkConst ``BinaryOp.sub, a, b]
  let pf := mkAppN (mkConst ``SubEq.sub_val) #[delta, a, b, sA, sB]
  let sC := mkAppN (mkConst ``SubEq.cSafe) #[delta, a, b, c, pf]
  return (c, sC, pf)

private meta def buildMulEq (delta s sS a sA : Expr) : MetaM (Expr × Expr × Expr) := do
  if ← isRealZeroExpr delta a then
    let z := mkApp (mkConst ``realZero) delta
    return (z, mkApp (mkConst ``realZero_safe) delta, mkAppN (mkConst ``MulEq.zero_right) #[delta, s])
  if ← isRealZeroExpr delta s then
    let z := mkApp (mkConst ``realZero) delta
    return (z, mkApp (mkConst ``realZero_safe) delta, mkAppN (mkConst ``MulEq.zero_left) #[delta, a])
  if ← isRealOneExpr delta a then
    return (s, sS, mkAppN (mkConst ``MulEq.one_right) #[delta, s, sS])
  if ← isRealOneExpr delta s then
    return (a, sA, mkAppN (mkConst ``MulEq.one_left) #[delta, a, sA])
  let someAll := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Domain) (mkConst ``Domain.all)
  let c := mkAppN (mkConst ``Phrase.binary)
    #[delta, mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkApp (mkConst ``Ty.real) (mkConst ``Domain.all),
      mkAppN (mkConst ``BinaryOp.mul)
        #[mkConst ``Domain.all, mkConst ``Domain.all, mkConst ``Domain.all, ← mkEqRefl someAll],
      s, a]
  let pf := mkAppN (mkConst ``MulEq.mul_val) #[delta, s, a, sS, sA]
  let sC := mkAppN (mkConst ``MulEq.cSafe) #[delta, s, a, c, pf]
  return (c, sC, pf)

private meta def mkUnivRegion (delta : Expr) : MetaM Expr := do
  let ty ← inferType (mkApp (mkConst ``realZero_safe) delta)
  return ty.appArg!

private meta structure CoeffTerm where
  expr : Expr
  safe : Expr
  items : List (Expr × Expr)

private meta def mkNilCoeffTerm (delta univ : Expr) : CoeffTerm :=
  let realAll := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
  { expr := mkApp2 (mkConst ``Phrase.listNil) delta realAll
    safe := mkApp3 (mkConst ``Safe.listNil) delta univ realAll
    items := [] }

private meta def mkConsCoeffTerm (delta univ h sH : Expr) (t : CoeffTerm) : CoeffTerm :=
  let realAll := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
  { expr := mkApp4 (mkConst ``Phrase.listCons) delta realAll h t.expr
    safe := mkAppN (mkConst ``Safe.listCons) #[delta, univ, realAll, h, t.expr, sH, t.safe]
    items := (h, sH) :: t.items }

private meta def mkBasisCoeffTerm (delta univ : Expr) : Nat → CoeffTerm
  | 0 =>
      mkConsCoeffTerm delta univ (mkApp (mkConst ``realOne) delta) (mkApp (mkConst ``realOne_safe) delta)
        (mkNilCoeffTerm delta univ)
  | k + 1 =>
      mkConsCoeffTerm delta univ (mkApp (mkConst ``realZero) delta) (mkApp (mkConst ``realZero_safe) delta)
        (mkBasisCoeffTerm delta univ k)

private meta def splitCoeffTerm (delta univ : Expr) (ct : CoeffTerm) : Option (Expr × Expr × CoeffTerm) :=
  match ct.items with
  | [] => none
  | (h, sH) :: rest =>
      let tailTerm := rest.foldr (init := mkNilCoeffTerm delta univ) fun (x, sx) acc =>
        mkConsCoeffTerm delta univ x sx acc
      some (h, sH, tailTerm)

private meta partial def buildRowsAdd (delta univ : Expr) (a b : CoeffTerm) : MetaM (CoeffTerm × Expr) := do
  match splitCoeffTerm delta univ a, splitCoeffTerm delta univ b with
  | none, _ =>
      return (b, mkAppN (mkConst ``RowsAdd.nil_left) #[delta, b.expr, b.safe])
  | _, none =>
      return (a, mkAppN (mkConst ``RowsAdd.nil_right) #[delta, a.expr, a.safe])
  | some (ah, sAh, at_), some (bh, sBh, bt) =>
      let (cHead, sHead, hHead) ← buildSumEq delta ah sAh bh sBh
      let (ct, hTail) ← buildRowsAdd delta univ at_ bt
      let c := mkConsCoeffTerm delta univ cHead sHead ct
      let pf := mkAppN (mkConst ``RowsAdd.cons)
        #[delta, ah, bh, cHead, at_.expr, bt.expr, ct.expr, hHead, hTail]
      return (c, pf)

private meta partial def buildRowsNeg (delta univ : Expr) (a : CoeffTerm) : MetaM (CoeffTerm × Expr) := do
  match splitCoeffTerm delta univ a with
  | none =>
      return (mkNilCoeffTerm delta univ, mkApp (mkConst ``RowsNeg.nil) delta)
  | some (ah, sAh, at_) =>
      let (cHead, sHead, hHead) ← buildNegEq delta ah sAh
      let (ct, hTail) ← buildRowsNeg delta univ at_
      let c := mkConsCoeffTerm delta univ cHead sHead ct
      let pf := mkAppN (mkConst ``RowsNeg.cons) #[delta, ah, cHead, at_.expr, ct.expr, hHead, hTail]
      return (c, pf)

private meta partial def buildRowsSub (delta univ : Expr) (a b : CoeffTerm) : MetaM (CoeffTerm × Expr) := do
  match splitCoeffTerm delta univ a, splitCoeffTerm delta univ b with
  | _, none =>
      return (a, mkAppN (mkConst ``RowsSub.nil_right) #[delta, a.expr, a.safe])
  | none, _ =>
      let (c, hNeg) ← buildRowsNeg delta univ b
      return (c, mkAppN (mkConst ``RowsSub.nil_left) #[delta, b.expr, c.expr, hNeg])
  | some (ah, sAh, at_), some (bh, sBh, bt) =>
      let (cHead, sHead, hHead) ← buildSubEq delta ah sAh bh sBh
      let (ct, hTail) ← buildRowsSub delta univ at_ bt
      let c := mkConsCoeffTerm delta univ cHead sHead ct
      let pf := mkAppN (mkConst ``RowsSub.cons)
        #[delta, ah, bh, cHead, at_.expr, bt.expr, ct.expr, hHead, hTail]
      return (c, pf)

private meta partial def buildRowsScale (delta univ s sS : Expr) (a : CoeffTerm) :
    MetaM (CoeffTerm × Expr) := do
  match splitCoeffTerm delta univ a with
  | none =>
      return (mkNilCoeffTerm delta univ, mkApp2 (mkConst ``RowsScale.nil) delta s)
  | some (ah, sAh, at_) =>
      let (cHead, sHead, hHead) ← buildMulEq delta s sS ah sAh
      let (ct, hTail) ← buildRowsScale delta univ s sS at_
      let c := mkConsCoeffTerm delta univ cHead sHead ct
      let pf := mkAppN (mkConst ``RowsScale.cons)
        #[delta, s, ah, cHead, at_.expr, ct.expr, hHead, hTail]
      return (c, pf)

private meta partial def buildSuffixAt (ending v : Expr) : MetaM (Option (Expr × Expr)) := do
  let ending := ending.consumeMData
  match ending.getAppFnArgs with
  | (``Suffix.refl, #[gamma]) =>
      let vTy ← whnfR (← inferType v)
      let a := vTy.getArg! 1
      let pf := mkApp3 (mkConst ``RePPL.Inference.Marginal.Network.Direct.SuffixAt.refl) gamma a v
      return some (v, pf)
  | (``Suffix.cons, #[gamma, delta, b, s]) =>
      let some (w, hRest) ← buildSuffixAt s v | return none
      let vTy ← whnfR (← inferType v)
      let a := vTy.getArg! 1
      let w' := mkApp4 (mkConst ``Var.tail) delta a b w
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.SuffixAt.cons)
        #[gamma, delta, b, a, s, v, w, hRest]
      return some (w', pf)
  | _ =>
      let ending' ← whnf ending
      if ending' != ending then buildSuffixAt ending' v else return none

private meta partial def buildReadsAt (reads v : Expr) : MetaM (Option (Expr × Expr)) := do
  let reads := reads.consumeMData
  let v := v.consumeMData
  match reads.getAppFnArgs with
  | (``Reads.cons, #[delta, latents, a, gamma, val, rest]) =>
      match v.getAppFnArgs with
      | (``Var.head, _) =>
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadsAt.head)
            #[delta, latents, a, gamma, val, rest]
          return some (val, pf)
      | (``Var.tail, #[_, _, _, vRest]) =>
          let some (valOut, hRest) ← buildReadsAt rest vRest | return none
          let vRestTy ← whnfR (← inferType vRest)
          let aOut := vRestTy.getArg! 1
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadsAt.tail)
            #[delta, latents, aOut, a, gamma, val, rest, vRest, valOut, hRest]
          return some (valOut, pf)
      | _ =>
          let v' ← whnfR v
          if v' != v then buildReadsAt reads v' else return none
  | (``Reads.same, #[delta, latents, gamma, ending]) =>
      let some (w, hSuf) ← buildSuffixAt ending v | return none
      let vTy ← whnfR (← inferType v)
      let a := vTy.getArg! 1
      let latentsCore := latents.consumeMData
      let (ctx, wInBack) ← match latentsCore.getAppFnArgs with
        | (``List.nil, _) => pure (delta, w)
        | (``List.cons, #[_, hd, tl]) =>
            if tl.consumeMData.isAppOf ``List.nil then
              pure (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Ty) hd delta,
                mkApp4 (mkConst ``Var.tail) delta a hd w)
            else
              pure (← mkAppM ``List.append #[latents, delta],
                ← mkAppOptM ``RePPL.Ch.Syntax.Binding.Append.inBack #[some delta, some latents, some a, some w])
        | _ =>
            pure (← mkAppM ``List.append #[latents, delta],
              ← mkAppOptM ``RePPL.Ch.Syntax.Binding.Append.inBack #[some delta, some latents, some a, some w])
      let val := mkApp3 (mkConst ``Phrase.var) ctx a wInBack
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadsAt.same)
        #[delta, latents, gamma, a, ending, v, w, hSuf]
      return some (val, pf)
  | _ =>
      let reads' ← whnf reads
      if reads' != reads then buildReadsAt reads' v else return none

private meta partial def stripInBack (latentsCount : Nat) (v : Expr) : MetaM (Option Expr) := do
  match latentsCount with
  | 0 =>
      let v := v.consumeMData
      if v.isAppOfArity ``RePPL.Ch.Syntax.Binding.Append.inBack 4 then
        return some (v.getArg! 3)
      return some v
  | n + 1 =>
      let v := v.consumeMData
      match v.getAppFnArgs with
      | (``Var.tail, #[_, _, _, rest]) => stripInBack n rest
      | _ =>
          let v' ← whnf v
          match v'.getAppFnArgs with
          | (``Var.tail, #[_, _, _, rest]) => stripInBack n rest
          | _ => return none

private meta partial def buildResidualOf (gamma delta frame reads latents : Expr) (latentsCount : Nat)
    (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← whnfR (e.consumeMData)
  match e.getAppFnArgs with
  | (``Phrase.literal, #[_, ty, form, val]) =>
      let res := mkApp4 (mkConst ``Phrase.literal) delta ty form val
      let pf := mkAppN (mkConst ``ResidualOf.literal) #[gamma, delta, frame, ty, form, val]
      return some (res, pf)
  | (``Phrase.var, #[_, ty, v]) =>
      let some (readVal, hAt) ← buildReadsAt reads v | return none
      let readVal ← whnfR (readVal.consumeMData)
      match readVal.getAppFnArgs with
      | (``Phrase.var, #[_, _, wInBack]) =>
          let some w ← stripInBack latentsCount wInBack | return none
          let res := mkApp3 (mkConst ``Phrase.var) delta ty w
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ResidualOf.var_at)
            #[gamma, delta, frame, ty, v, w, hAt]
          return some (res, pf)
      | _ => return none
  | (``Phrase.unary, #[_, arg, resTy, op, inner]) =>
      let some (inner', hInner) ← buildResidualOf gamma delta frame reads latents latentsCount inner
        | return none
      let res := mkApp5 (mkConst ``Phrase.unary) delta arg resTy op inner'
      let pf := mkAppN (mkConst ``ResidualOf.unary)
        #[gamma, delta, frame, arg, resTy, op, inner, inner', hInner]
      return some (res, pf)
  | (``Phrase.binary, #[_, l, r, resTy, op, e1, e2]) =>
      let some (e1', h1) ← buildResidualOf gamma delta frame reads latents latentsCount e1 | return none
      let some (e2', h2) ← buildResidualOf gamma delta frame reads latents latentsCount e2 | return none
      let res := mkAppN (mkConst ``Phrase.binary) #[delta, l, r, resTy, op, e1', e2']
      let pf := mkAppN (mkConst ``ResidualOf.binary)
        #[gamma, delta, frame, l, r, resTy, op, e1, e1', e2, e2', h1, h2]
      return some (res, pf)
  | (``Phrase.projectFirst, #[_, l, r, inner]) =>
      let some (inner', hInner) ← buildResidualOf gamma delta frame reads latents latentsCount inner
        | return none
      let res := mkApp4 (mkConst ``Phrase.projectFirst) delta l r inner'
      let pf := mkAppN (mkConst ``ResidualOf.projectFirst)
        #[gamma, delta, frame, l, r, inner, inner', hInner]
      return some (res, pf)
  | (``Phrase.projectSecond, #[_, l, r, inner]) =>
      let some (inner', hInner) ← buildResidualOf gamma delta frame reads latents latentsCount inner
        | return none
      let res := mkApp4 (mkConst ``Phrase.projectSecond) delta l r inner'
      let pf := mkAppN (mkConst ``ResidualOf.projectSecond)
        #[gamma, delta, frame, l, r, inner, inner', hInner]
      return some (res, pf)
  | (``Phrase.pair, #[_, l, r, e1, e2]) =>
      let some (e1', h1) ← buildResidualOf gamma delta frame reads latents latentsCount e1 | return none
      let some (e2', h2) ← buildResidualOf gamma delta frame reads latents latentsCount e2 | return none
      let res := mkApp5 (mkConst ``Phrase.pair) delta l r e1' e2'
      let pf := mkAppN (mkConst ``ResidualOf.pair)
        #[gamma, delta, frame, l, r, e1, e1', e2, e2', h1, h2]
      return some (res, pf)
  | _ => return none

private meta partial def buildRowAt (gamma delta univ frame reads latents indexExpr readingExpr : Expr)
    (latentsCount : Nat) (mean : Expr) : MetaM (Option (Expr × Expr × CoeffTerm × Expr)) := do
  let mean ← whnfR (mean.consumeMData)
  if let some (res, hRes) ← buildResidualOf gamma delta frame reads latents latentsCount mean then
    let sRes ← mkAppM ``ResidualOf.resSafe #[hRes]
    let pf := mkAppN (mkConst ``rowAt_const) #[gamma, delta, frame, mean, res, indexExpr, hRes]
    return some (res, sRes, mkNilCoeffTerm delta univ, pf)
  match mean.getAppFnArgs with
  | (``Phrase.var, #[_, _, v]) =>
      let some (readVal, hAt) ← buildReadsAt reads v | return none
      let readVal ← whnfR (readVal.consumeMData)
      match readVal.getAppFnArgs with
      | (``placeAt, #[_, kExpr, nodesVar]) =>
          let some k ← Meta.getNatValue? kExpr | return none
          let inF ← reduceVar (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Append.inFront
            #[some delta, some latents, some (mkConst ``Nodes), some indexExpr])
          let nodesVar' ← reduceVar nodesVar
          unless ← isDefEq nodesVar' inF do return none
          let kLit := mkNatLit k
          let off := mkApp (mkConst ``realZero) delta
          let sOff := mkApp (mkConst ``realZero_safe) delta
          let coeffs := mkBasisCoeffTerm delta univ k
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.rowAt_place_at)
            #[gamma, delta, frame, v, indexExpr, kLit, hAt]
          return some (off, sOff, coeffs, pf)
      | _ => return none
  | (``Phrase.binary, #[_, _, _, _, op, e1, e2]) =>
      if op.isAppOf ``BinaryOp.add then
        let some (o1, sO1, c1, h1) ←
          buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount e1 | return none
        let some (o2, sO2, c2, h2) ←
          buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount e2 | return none
        let (o, sO, hOff) ← buildSumEq delta o1 sO1 o2 sO2
        let (c, hCoeff) ← buildRowsAdd delta univ c1 c2
        let pf := mkAppN (mkConst ``rowAt_add)
          #[gamma, delta, frame, e1, e2, readingExpr, o1, o2, o, c1.expr, c2.expr, c.expr, h1, h2, hOff, hCoeff]
        return some (o, sO, c, pf)
      else if op.isConstOf ``BinaryOp.sub then
        let some (o1, sO1, c1, h1) ←
          buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount e1 | return none
        let some (o2, sO2, c2, h2) ←
          buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount e2 | return none
        let (o, sO, hOff) ← buildSubEq delta o1 sO1 o2 sO2
        let (c, hCoeff) ← buildRowsSub delta univ c1 c2
        let pf := mkAppN (mkConst ``rowAt_sub)
          #[gamma, delta, frame, e1, e2, readingExpr, o1, o2, o, c1.expr, c2.expr, c.expr, h1, h2, hOff, hCoeff]
        return some (o, sO, c, pf)
      else if op.isAppOf ``BinaryOp.mul then
        let opArgs := op.getAppArgs
        if opArgs.size == 4 then
          let dL ← whnf opArgs[0]!
          let dR ← whnf opArgs[1]!
          let rowPf := opArgs[3]!
          if let some (s', hS) ← buildResidualOf gamma delta frame reads latents latentsCount e1 then
            let some (o1, sO1, c1, hE) ←
              buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount e2 | return none
            let sS ← mkAppM ``ResidualOf.resSafe #[hS]
            if dL.isConstOf ``Domain.all then
              let (o, sO, hOff) ← buildMulEq delta s' sS o1 sO1
              let (c, hCoeff) ← buildRowsScale delta univ s' sS c1
              let pf := mkAppN (mkConst ``rowAt_mul_left)
                #[gamma, delta, frame, e1, e2, s', readingExpr, o1, o, c1.expr, c.expr, hS, hE, hOff, hCoeff]
              return some (o, sO, c, pf)
            else
              let realD := mkApp (mkConst ``Ty.real) dL
              let realAll := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
              let widenOp := mkApp3 (mkConst ``UnaryOp.widen) dL (mkConst ``Domain.all)
                (mkApp (mkConst ``domainLeAll) dL)
              let sWiden := mkApp5 (mkConst ``Phrase.unary) delta realD realAll widenOp s'
              let sSWiden := mkAppN (mkConst ``Safe.unary) #[delta, univ, realD, realAll, widenOp, s', sS]
              let (o, sO, hOff) ← buildMulEq delta sWiden sSWiden o1 sO1
              let (c, hCoeff) ← buildRowsScale delta univ sWiden sSWiden c1
              let pf := mkAppN (mkConst ``rowAt_mul_left_dom)
                #[gamma, delta, frame, dL, rowPf, e1, e2, s', readingExpr, o1, o, c1.expr, c.expr,
                  hS, hE, hOff, hCoeff]
              return some (o, sO, c, pf)
          else if let some (s', hS) ← buildResidualOf gamma delta frame reads latents latentsCount e2 then
            let some (o1, sO1, c1, hE) ←
              buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount e1 | return none
            let sS ← mkAppM ``ResidualOf.resSafe #[hS]
            if dR.isConstOf ``Domain.all then
              let (o, sO, hOff) ← buildMulEq delta s' sS o1 sO1
              let (c, hCoeff) ← buildRowsScale delta univ s' sS c1
              let pf := mkAppN (mkConst ``rowAt_mul_right)
                #[gamma, delta, frame, e1, e2, s', readingExpr, o1, o, c1.expr, c.expr, hE, hS, hOff, hCoeff]
              return some (o, sO, c, pf)
            else
              let realD := mkApp (mkConst ``Ty.real) dR
              let realAll := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
              let widenOp := mkApp3 (mkConst ``UnaryOp.widen) dR (mkConst ``Domain.all)
                (mkApp (mkConst ``domainLeAll) dR)
              let sWiden := mkApp5 (mkConst ``Phrase.unary) delta realD realAll widenOp s'
              let sSWiden := mkAppN (mkConst ``Safe.unary) #[delta, univ, realD, realAll, widenOp, s', sS]
              let (o, sO, hOff) ← buildMulEq delta sWiden sSWiden o1 sO1
              let (c, hCoeff) ← buildRowsScale delta univ sWiden sSWiden c1
              let pf := mkAppN (mkConst ``rowAt_mul_right_dom)
                #[gamma, delta, frame, dR, rowPf, e1, e2, s', readingExpr, o1, o, c1.expr, c.expr,
                  hE, hS, hOff, hCoeff]
              return some (o, sO, c, pf)
          else return none
        else return none
      else return none
  | (``Phrase.unary, #[_, _, _, op, inner]) =>
      if op.isConstOf ``UnaryOp.neg then
        let some (o1, sO1, c1, hE) ←
          buildRowAt gamma delta univ frame reads latents indexExpr readingExpr latentsCount inner | return none
        let (o, sO, hOff) ← buildNegEq delta o1 sO1
        let (c, hCoeff) ← buildRowsNeg delta univ c1
        let pf := mkAppN (mkConst ``rowAt_neg)
          #[gamma, delta, frame, inner, readingExpr, o1, o, c1.expr, c.expr, hE, hOff, hCoeff]
        return some (o, sO, c, pf)
      else return none
  | _ => return none

syntax (name := networkRow) "network_row% " term:max : term

private meta def tryDirectNetworkRow (stxArg : Syntax) (expected gamma delta frame mean : Expr) :
    Term.TermElabM (Option Expr) := do
  let frameWhnf ← whnf frame
  unless frameWhnf.isAppOfArity ``Frame.mk 5 do return none
  let latents := frameWhnf.getArg! 2
  let reads := frameWhnf.getArg! 4
  let latentsList ← RePPL.Ch.Surface.Strengthen.contextTypes latents
  let indexType := mkApp2 (mkConst ``Var) latents (mkConst ``Nodes)
  let indexExpr ← Term.elabTermEnsuringType stxArg indexType
  Term.synthesizeSyntheticMVarsNoPostponing
  let indexExpr ← instantiateMVars indexExpr
  let readingExpr ← mkAppM ``Phrase.var
    #[← mkAppOptM ``RePPL.Ch.Syntax.Binding.Append.inFront
        #[some delta, some latents, some (mkConst ``Nodes), some indexExpr]]
  let univ ← mkUnivRegion delta
  let some (_, _, _, pf) ← buildRowAt gamma delta univ frame reads latents indexExpr readingExpr
      latentsList.size mean | return none
  if ← withAssignableSyntheticOpaque (isDefEq (← inferType pf) expected) then
    return some pf
  return none

@[term_elab networkRow] meta def elabNetworkRow : Term.TermElab := fun stx expected? => do
  let some expected := expected?
    | Term.tryPostpone; throwError "network_row%: no row fact is expected here"
  let expected ← instantiateMVars (← whnfR expected)
  unless expected.isAppOf ``RePPL.Inference.Marginal.Linear.RowAt do
    Term.tryPostpone
    throwError "network_row%: no row fact is expected here{indentExpr expected}"
  let arguments := expected.getAppArgs
  let gamma := arguments[0]!
  let delta := arguments[1]!
  let frame := arguments[arguments.size - 5]!
  let mean := arguments[arguments.size - 4]!
  if frame.hasExprMVar || mean.hasExprMVar then
    Term.tryPostpone
    throwError "network_row%: the frame and the mean are not determined{indentExpr expected}"
  let arg := stx.getArg 1
  if let some pf ← tryDirectNetworkRow arg expected gamma delta frame mean then
    return pf
  Term.elabTerm
    (mkNode ``RePPL.Inference.Marginal.Linear.Script.affineRow #[mkAtom "affine_row%", arg])
    expected?

meta def stepRules : Plan.Step Read.Payload → List Rule
  | .alias => [.alias]
  | .pass => [.pass]
  | .network _ _ count => [.network count]
  | .grow _ node _ => [.grow node]
  | .absorbRow _ count => [.absorbRow count]
  | .newest _ keep drop => [.newest keep drop]
  | _ => []

meta partial def scriptOf : Plan.Plan Read.Payload → Script
  | .steps trace => .steps (trace.flatMap (stepRules ·.1))
  | .lift body => .lift (scriptOf body)
  | .enter _ body => scriptOf body
  | .seq first (.steps []) => scriptOf first
  | .seq (.steps []) rest => scriptOf rest
  | .seq first rest => .seq (scriptOf first) (scriptOf rest)
  | .block body _ _ _ => .block (scriptOf body)
  | .branch _ left right => .branch (scriptOf left) (scriptOf right)
  | .loop _ _ initial turn => .loop (scriptOf initial) (scriptOf turn)

meta partial def usesNetwork : Script → Bool
  | .steps rules => rules.any fun
      | .network _ | .grow _ | .absorbRow _ | .newest _ _ => true
      | _ => false
  | .lift body | .block body => usesNetwork body
  | .seq first rest | .loop first rest | .branch first rest => usesNetwork first || usesNetwork rest

private meta def tyTy : Expr := mkConst ``Ty
private meta def nodesTy : Expr := mkConst ``Nodes
private meta def rowsTy : Expr := mkConst ``Rows
private meta def unitTy : Expr := mkConst ``Ty.unit
private meta def realAllTy : Expr := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
private meta def realPosTy : Expr := mkApp (mkConst ``Ty.real) (mkConst ``Domain.positive)
private meta def realNonnegTy : Expr := mkApp (mkConst ``Ty.real) (mkConst ``Domain.nonneg)
private meta def probGrade : Expr := mkConst ``Grade.prob
private meta def sfinGrade : Expr := mkConst ``Grade.sfin
private meta def rowsPairTy : Expr := mkApp2 (mkConst ``Ty.product) rowsTy rowsTy
private meta def updPairTy : Expr := mkApp2 (mkConst ``Ty.product) realNonnegTy rowsTy
private meta def nilTyCtx : Expr := mkApp (mkConst ``List.nil [Level.zero]) tyTy
private meta def nodesSingletonCtx : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) tyTy nodesTy nilTyCtx

private meta def mkConsCtx (a ctx : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) tyTy a ctx

private meta def mkVarHead (ctx a : Expr) : Expr :=
  mkApp2 (mkConst ``Var.head) ctx a

private meta def mkVarTail (ctx a b v : Expr) : Expr :=
  mkApp4 (mkConst ``Var.tail) ctx a b v

private meta def mkPhraseVar (ctx a v : Expr) : Expr :=
  mkApp3 (mkConst ``Phrase.var) ctx a v

private meta def mkPlaceAt (ctx : Expr) (k : Nat) (v : Expr) : Expr :=
  mkApp3 (mkConst ``placeAt) ctx (mkNatLit k) v

private meta def mkSuffixRefl (ctx : Expr) : Expr :=
  mkApp (mkConst ``Suffix.refl) ctx

private meta def mkSuffixCons (g0 g a s : Expr) : Expr :=
  mkApp4 (mkConst ``Suffix.cons) g0 g a s

private meta def mkReadsSame (delta latents gamma ending : Expr) : Expr :=
  mkApp4 (mkConst ``Reads.same) delta latents gamma ending

private meta def mkReadsCons (delta latents gamma a val rest : Expr) : Expr :=
  mkAppN (mkConst ``Reads.cons) #[delta, latents, a, gamma, val, rest]

private meta def mkNetCells (delta : Expr) (count : Nat) (place : Expr) : Expr :=
  let fitD := mkApp (mkConst ``fitDraws) (mkNatLit count)
  let cell := mkAppN (mkConst ``Cell.root) #[delta, nilTyCtx, nodesTy, rowsTy, fitD, place]
  mkAppN (mkConst ``Cells.cons) #[delta, nodesTy, nilTyCtx, cell, mkApp (mkConst ``Cells.nil) delta]

private meta def mkNetFrame (delta gamma : Expr) (count : Nat) (place reads : Expr) : Expr :=
  mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.netFrame)
    #[delta, gamma, mkNatLit count, place, reads]

private meta def isProbGrade (g : Expr) : MetaM Bool := do
  let g := g.consumeMData
  if g.isConstOf ``Grade.prob then return true
  if g.isConstOf ``Grade.sfin then return false
  return (← whnf g).isConstOf ``Grade.prob

private meta def joinGrades (g1 g2 : Expr) : MetaM Expr := do
  if (← isProbGrade g1) && (← isProbGrade g2) then return probGrade
  return sfinGrade

private meta def mkNatLtProof (k n : Nat) : MetaM Expr := do
  let diff := n - k - 1
  let lhs := mkApp2 (mkConst ``Nat.sub) (mkNatLit n) (mkNatLit k)
  let rhs := mkApp (mkConst ``Nat.succ) (mkNatLit diff)
  let eqPf ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
  mkAppOptM ``Nat.lt_of_sub_eq_succ #[some (mkNatLit n), some (mkNatLit k), some (mkNatLit diff), some eqPf]

private meta def mkNatAddEqProof (turn newIdx oldIdx : Nat) : MetaM Expr := do
  let lhs ← mkAppM ``HAdd.hAdd #[mkNatLit turn, mkNatLit newIdx]
  mkExpectedTypeHint (← mkEqRefl (mkNatLit oldIdx)) (← mkEq lhs (mkNatLit oldIdx))

private meta partial def shapeToUnpackTerm (count offset : Nat) (ctx : Expr) :
    Shape → MetaM (Expr × Expr × Expr)
  | .leaf => do
      let hk ← mkNatLtProof offset count
      let uTerm := mkApp3 (mkConst ``UnpackTerm.place) (mkNatLit count) (mkNatLit offset) hk
      let nodesHead := mkVarHead ctx.appArg! nodesTy
      let placeExpr := mkPlaceAt ctx offset nodesHead
      return (uTerm, realAllTy, placeExpr)
  | .pair first second => do
      let (uL, tL, pL) ← shapeToUnpackTerm count offset ctx first
      let (uR, tR, pR) ← shapeToUnpackTerm count (offset + first.size) ctx second
      let uTerm := mkApp5 (mkConst ``UnpackTerm.pair) (mkNatLit count) tL tR uL uR
      let pairTy := mkApp2 (mkConst ``Ty.product) tL tR
      let pairVal := mkApp5 (mkConst ``Phrase.pair) ctx tL tR pL pR
      return (uTerm, pairTy, pairVal)

private meta partial def parseUnpackTerm (count : Nat) (valRead : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let v := valRead.consumeMData
  match v.getAppFnArgs with
  | (``placeAt, #[_, kExpr, nodesVar]) =>
      unless nodesVar.consumeMData.isAppOf ``Var.head do return none
      let some k ← Meta.getNatValue? kExpr | return none
      unless k < count do return none
      let hk ← mkNatLtProof k count
      let uTerm := mkApp3 (mkConst ``UnpackTerm.place) (mkNatLit count) (mkNatLit k) hk
      return some (uTerm, realAllTy)
  | (``Phrase.pair, #[_, aTy, bTy, a, b]) =>
      let some (uL, _) ← parseUnpackTerm count a | return none
      let some (uR, _) ← parseUnpackTerm count b | return none
      let uTerm := mkApp5 (mkConst ``UnpackTerm.pair) (mkNatLit count) aTy bTy uL uR
      return some (uTerm, mkApp2 (mkConst ``Ty.product) aTy bTy)
  | _ => return none

private meta partial def buildReadVal (delta gamma reads value : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let value ← whnfR (value.consumeMData)
  let ndCtx := mkConsCtx nodesTy delta
  match value.getAppFnArgs with
  | (``Phrase.var, #[_, ty, v]) =>
      let some (valRead, hAt) ← buildReadsAt reads v | return none
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.var)
        #[delta, nodesSingletonCtx, gamma, reads, ty, v, valRead, hAt]
      return some (valRead, pf)
  | (``Phrase.projectFirst, #[_, aTy, bTy, inner]) =>
      let some (innerRead, hInner) ← buildReadVal delta gamma reads inner | return none
      match innerRead.consumeMData.getAppFnArgs with
      | (``Phrase.pair, #[_, _, _, aRead, bRead]) =>
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.projFst)
            #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, inner, aRead, bRead, hInner]
          return some (aRead, pf)
      | _ =>
          let outRead := mkApp4 (mkConst ``Phrase.projectFirst) ndCtx aTy bTy innerRead
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.projFstVal)
            #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, inner, innerRead, hInner]
          return some (outRead, pf)
  | (``Phrase.projectSecond, #[_, aTy, bTy, inner]) =>
      let some (innerRead, hInner) ← buildReadVal delta gamma reads inner | return none
      match innerRead.consumeMData.getAppFnArgs with
      | (``Phrase.pair, #[_, _, _, aRead, bRead]) =>
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.projSnd)
            #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, inner, aRead, bRead, hInner]
          return some (bRead, pf)
      | _ =>
          let outRead := mkApp4 (mkConst ``Phrase.projectSecond) ndCtx aTy bTy innerRead
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.projSndVal)
            #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, inner, innerRead, hInner]
          return some (outRead, pf)
  | (``Phrase.pair, #[_, aTy, bTy, a, b]) =>
      let some (aRead, hA) ← buildReadVal delta gamma reads a | return none
      let some (bRead, hB) ← buildReadVal delta gamma reads b | return none
      let outRead := mkApp5 (mkConst ``Phrase.pair) ndCtx aTy bTy aRead bRead
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.pair)
        #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, a, aRead, b, bRead, hA, hB]
      return some (outRead, pf)
  | (``Phrase.unit, #[_]) =>
      let outRead := mkApp (mkConst ``Phrase.unit) ndCtx
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.unit)
        #[delta, nodesSingletonCtx, gamma, reads]
      return some (outRead, pf)
  | (``Phrase.literal, #[_, aTy, form, litVal]) =>
      let outRead := mkApp4 (mkConst ``Phrase.literal) ndCtx aTy form litVal
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.literal)
        #[delta, nodesSingletonCtx, gamma, reads, aTy, form, litVal]
      return some (outRead, pf)
  | (``Phrase.unary, #[_, aTy, bTy, op, inner]) =>
      let some (innerRead, hInner) ← buildReadVal delta gamma reads inner | return none
      let outRead := mkApp5 (mkConst ``Phrase.unary) ndCtx aTy bTy op innerRead
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.unary)
        #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, op, inner, innerRead, hInner]
      return some (outRead, pf)
  | (``Phrase.binary, #[_, aTy, bTy, cTy, op, e1, e2]) =>
      let some (e1Read, h1) ← buildReadVal delta gamma reads e1 | return none
      let some (e2Read, h2) ← buildReadVal delta gamma reads e2 | return none
      let outRead := mkAppN (mkConst ``Phrase.binary) #[ndCtx, aTy, bTy, cTy, op, e1Read, e2Read]
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadVal.binary)
        #[delta, nodesSingletonCtx, gamma, reads, aTy, bTy, cTy, op, e1, e1Read, e2, e2Read, h1, h2]
      return some (outRead, pf)
  | _ => return none

private meta partial def buildKeptRead (count : Nat) (bTy delta val : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let v := val.consumeMData
  let nextDelta := mkConsCtx bTy delta
  let ndNext := mkConsCtx nodesTy nextDelta
  match v.getAppFnArgs with
  | (``placeAt, #[_, kExpr, nodesVar]) =>
      unless nodesVar.consumeMData.isAppOf ``Var.head do return none
      let some k ← Meta.getNatValue? kExpr | return none
      unless k < count do return none
      let hk ← mkNatLtProof k count
      let outVal := mkPlaceAt ndNext k (mkVarHead nextDelta nodesTy)
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.place)
        #[mkNatLit count, bTy, delta, mkNatLit k, hk]
      return some (outVal, pf)
  | (``Phrase.pair, #[_, a1, a2, a, b]) =>
      let some (a', hA) ← buildKeptRead count bTy delta a | return none
      let some (b', hB) ← buildKeptRead count bTy delta b | return none
      let outVal := mkApp5 (mkConst ``Phrase.pair) ndNext a1 a2 a' b'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.pair)
        #[mkNatLit count, bTy, delta, a1, a2, a, a', b, b', hA, hB]
      return some (outVal, pf)
  | (``Phrase.unit, #[_]) =>
      let outVal := mkApp (mkConst ``Phrase.unit) ndNext
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.unit)
        #[mkNatLit count, bTy, delta]
      return some (outVal, pf)
  | (``Phrase.var, #[_, ty, varExpr]) =>
      match varExpr.consumeMData.getAppFnArgs with
      | (``Var.tail, #[_, _, _, w]) =>
          let w' := mkVarTail nextDelta ty nodesTy (mkVarTail delta ty bTy w)
          let outVal := mkPhraseVar ndNext ty w'
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.varBack)
            #[mkNatLit count, bTy, delta, ty, w]
          return some (outVal, pf)
      | _ => return none
  | (``Phrase.projectFirst, #[_, a1, a2, inner]) =>
      let some (inner', hInner) ← buildKeptRead count bTy delta inner | return none
      let outVal := mkApp4 (mkConst ``Phrase.projectFirst) ndNext a1 a2 inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.projFst)
        #[mkNatLit count, bTy, delta, a1, a2, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.projectSecond, #[_, a1, a2, inner]) =>
      let some (inner', hInner) ← buildKeptRead count bTy delta inner | return none
      let outVal := mkApp4 (mkConst ``Phrase.projectSecond) ndNext a1 a2 inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.projSnd)
        #[mkNatLit count, bTy, delta, a1, a2, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.literal, #[_, aTy, form, litVal]) =>
      let outVal := mkApp4 (mkConst ``Phrase.literal) ndNext aTy form litVal
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.literal)
        #[mkNatLit count, bTy, delta, aTy, form, litVal]
      return some (outVal, pf)
  | (``Phrase.unary, #[_, a1, a2, op, inner]) =>
      let some (inner', hInner) ← buildKeptRead count bTy delta inner | return none
      let outVal := mkApp5 (mkConst ``Phrase.unary) ndNext a1 a2 op inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.unary)
        #[mkNatLit count, bTy, delta, a1, a2, op, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.binary, #[_, a1, a2, a3, op, e1, e2]) =>
      let some (e1', h1) ← buildKeptRead count bTy delta e1 | return none
      let some (e2', h2) ← buildKeptRead count bTy delta e2 | return none
      let outVal := mkAppN (mkConst ``Phrase.binary) #[ndNext, a1, a2, a3, op, e1', e2']
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.KeptRead.binary)
        #[mkNatLit count, bTy, delta, a1, a2, a3, op, e1, e1', e2, e2', h1, h2]
      return some (outVal, pf)
  | _ => return none

private meta partial def buildShiftRead (delta delta' rho : Expr)
    (shiftVar : Expr → Expr → Expr) (val : Expr) : MetaM (Option (Expr × Expr)) := do
  let v := val.consumeMData
  let ndNext := mkConsCtx nodesTy delta'
  match v.getAppFnArgs with
  | (``placeAt, #[_, kExpr, nodesVar]) =>
      unless nodesVar.consumeMData.isAppOf ``Var.head do return none
      let some k ← Meta.getNatValue? kExpr | return none
      let outVal := mkPlaceAt ndNext k (mkVarHead delta' nodesTy)
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.place)
        #[delta, delta', rho, mkNatLit k]
      return some (outVal, pf)
  | (``Phrase.pair, #[_, a1, a2, a, b]) =>
      let some (a', hA) ← buildShiftRead delta delta' rho shiftVar a | return none
      let some (b', hB) ← buildShiftRead delta delta' rho shiftVar b | return none
      let outVal := mkApp5 (mkConst ``Phrase.pair) ndNext a1 a2 a' b'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.pair)
        #[delta, delta', rho, a1, a2, a, a', b, b', hA, hB]
      return some (outVal, pf)
  | (``Phrase.unit, #[_]) =>
      let outVal := mkApp (mkConst ``Phrase.unit) ndNext
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.unit)
        #[delta, delta', rho]
      return some (outVal, pf)
  | (``Phrase.var, #[_, ty, varExpr]) =>
      match varExpr.consumeMData.getAppFnArgs with
      | (``Var.tail, #[_, _, _, w]) =>
          let w' := mkVarTail delta' ty nodesTy (shiftVar ty w)
          let outVal := mkPhraseVar ndNext ty w'
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.varBack)
            #[delta, delta', rho, ty, w]
          return some (outVal, pf)
      | _ => return none
  | (``Phrase.projectFirst, #[_, a1, a2, inner]) =>
      let some (inner', hInner) ← buildShiftRead delta delta' rho shiftVar inner | return none
      let outVal := mkApp4 (mkConst ``Phrase.projectFirst) ndNext a1 a2 inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.projFst)
        #[delta, delta', rho, a1, a2, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.projectSecond, #[_, a1, a2, inner]) =>
      let some (inner', hInner) ← buildShiftRead delta delta' rho shiftVar inner | return none
      let outVal := mkApp4 (mkConst ``Phrase.projectSecond) ndNext a1 a2 inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.projSnd)
        #[delta, delta', rho, a1, a2, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.literal, #[_, aTy, form, litVal]) =>
      let outVal := mkApp4 (mkConst ``Phrase.literal) ndNext aTy form litVal
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.literal)
        #[delta, delta', rho, aTy, form, litVal]
      return some (outVal, pf)
  | (``Phrase.unary, #[_, a1, a2, op, inner]) =>
      let some (inner', hInner) ← buildShiftRead delta delta' rho shiftVar inner | return none
      let outVal := mkApp5 (mkConst ``Phrase.unary) ndNext a1 a2 op inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.unary)
        #[delta, delta', rho, a1, a2, op, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.binary, #[_, a1, a2, a3, op, e1, e2]) =>
      let some (e1', h1) ← buildShiftRead delta delta' rho shiftVar e1 | return none
      let some (e2', h2) ← buildShiftRead delta delta' rho shiftVar e2 | return none
      let outVal := mkAppN (mkConst ``Phrase.binary) #[ndNext, a1, a2, a3, op, e1', e2']
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ShiftRead.binary)
        #[delta, delta', rho, a1, a2, a3, op, e1, e1', e2, e2', h1, h2]
      return some (outVal, pf)
  | _ => return none

private meta partial def buildCutRead (turn : Nat) (delta val : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let v := val.consumeMData
  let ndCtx := mkConsCtx nodesTy delta
  match v.getAppFnArgs with
  | (``placeAt, #[_, kExpr, nodesVar]) =>
      unless nodesVar.consumeMData.isAppOf ``Var.head do return none
      let some oldIdx ← Meta.getNatValue? kExpr | return none
      if oldIdx < turn then return none
      let newIdx := oldIdx - turn
      let hEq ← mkNatAddEqProof turn newIdx oldIdx
      let outVal := mkPlaceAt ndCtx newIdx (mkVarHead delta nodesTy)
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.place)
        #[mkNatLit turn, delta, mkNatLit oldIdx, mkNatLit newIdx, hEq]
      return some (outVal, pf)
  | (``Phrase.pair, #[_, a1, a2, a, b]) =>
      let some (a', hA) ← buildCutRead turn delta a | return none
      let some (b', hB) ← buildCutRead turn delta b | return none
      let outVal := mkApp5 (mkConst ``Phrase.pair) ndCtx a1 a2 a' b'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.pair)
        #[mkNatLit turn, delta, a1, a2, a, a', b, b', hA, hB]
      return some (outVal, pf)
  | (``Phrase.unit, #[_]) =>
      let outVal := mkApp (mkConst ``Phrase.unit) ndCtx
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.unit)
        #[mkNatLit turn, delta]
      return some (outVal, pf)
  | (``Phrase.var, #[_, ty, varExpr]) =>
      match varExpr.consumeMData.getAppFnArgs with
      | (``Var.tail, #[_, _, _, w]) =>
          let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.varBack)
            #[mkNatLit turn, delta, ty, w]
          return some (v, pf)
      | _ => return none
  | (``Phrase.projectFirst, #[_, a1, a2, inner]) =>
      let some (inner', hInner) ← buildCutRead turn delta inner | return none
      let outVal := mkApp4 (mkConst ``Phrase.projectFirst) ndCtx a1 a2 inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.projFst)
        #[mkNatLit turn, delta, a1, a2, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.projectSecond, #[_, a1, a2, inner]) =>
      let some (inner', hInner) ← buildCutRead turn delta inner | return none
      let outVal := mkApp4 (mkConst ``Phrase.projectSecond) ndCtx a1 a2 inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.projSnd)
        #[mkNatLit turn, delta, a1, a2, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.literal, #[_, aTy, form, litVal]) =>
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.literal)
        #[mkNatLit turn, delta, aTy, form, litVal]
      return some (v, pf)
  | (``Phrase.unary, #[_, a1, a2, op, inner]) =>
      let some (inner', hInner) ← buildCutRead turn delta inner | return none
      let outVal := mkApp5 (mkConst ``Phrase.unary) ndCtx a1 a2 op inner'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.unary)
        #[mkNatLit turn, delta, a1, a2, op, inner, inner', hInner]
      return some (outVal, pf)
  | (``Phrase.binary, #[_, a1, a2, a3, op, e1, e2]) =>
      let some (e1', h1) ← buildCutRead turn delta e1 | return none
      let some (e2', h2) ← buildCutRead turn delta e2 | return none
      let outVal := mkAppN (mkConst ``Phrase.binary) #[ndCtx, a1, a2, a3, op, e1', e2']
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutRead.binary)
        #[mkNatLit turn, delta, a1, a2, a3, op, e1, e1', e2, e2', h1, h2]
      return some (outVal, pf)
  | _ => return none

private meta partial def buildLatentOnly (delta delta' val : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let v := val.consumeMData
  let ndNext := mkConsCtx nodesTy delta'
  match v.getAppFnArgs with
  | (``placeAt, #[_, kExpr, nodesVar]) =>
      unless nodesVar.consumeMData.isAppOf ``Var.head do return none
      let some k ← Meta.getNatValue? kExpr | return none
      let outVal := mkPlaceAt ndNext k (mkVarHead delta' nodesTy)
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.LatentOnly.place)
        #[delta, delta', mkNatLit k]
      return some (outVal, pf)
  | (``Phrase.pair, #[_, a1, a2, a, b]) =>
      let some (a', hA) ← buildLatentOnly delta delta' a | return none
      let some (b', hB) ← buildLatentOnly delta delta' b | return none
      let outVal := mkApp5 (mkConst ``Phrase.pair) ndNext a1 a2 a' b'
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.LatentOnly.pair)
        #[delta, delta', a1, a2, a, a', b, b', hA, hB]
      return some (outVal, pf)
  | (``Phrase.unit, #[_]) =>
      let outVal := mkApp (mkConst ``Phrase.unit) ndNext
      let pf := mkApp2 (mkConst ``RePPL.Inference.Marginal.Network.Direct.LatentOnly.unit) delta delta'
      return some (outVal, pf)
  | (``Phrase.literal, #[_, aTy, form, litVal]) =>
      let outVal := mkApp4 (mkConst ``Phrase.literal) ndNext aTy form litVal
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.LatentOnly.literal)
        #[delta, delta', aTy, form, litVal]
      return some (outVal, pf)
  | _ => return none

private meta structure DirectReadEntry where
  ty : Expr
  val : Expr
  deriving Inhabited

private meta structure DirectState where
  count : Nat
  gamma0 : Expr
  delta0 : Expr
  gamma : Expr
  delta : Expr
  sourceBase : Expr
  residualBase : Expr
  place : Expr
  reads : Expr
  prefixEntries : List DirectReadEntry
  ending : Expr

private meta structure DirectResult where
  finalCount : Nat
  resGrade : Expr
  residual : Expr
  retVal : Expr
  after : Expr
  proof : Expr
  isTrivialRet : Bool := false

private meta def buildGrownReads (st : DirectState) (bTy : Expr) :
    MetaM (List DirectReadEntry × Expr × Expr) := do
  let nextDelta := mkConsCtx bTy st.delta
  let nextEnding := mkSuffixCons st.gamma0 st.delta bTy st.ending
  let mut curGamma := st.gamma0
  let mut curReads := mkReadsSame st.delta nodesSingletonCtx st.gamma0 st.ending
  let mut curReads' := mkReadsSame nextDelta nodesSingletonCtx st.gamma0 nextEnding
  let mut hReads := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.GrownReads.same)
    #[mkNatLit st.count, bTy, st.delta, st.gamma0, st.ending]
  let mut newEntriesRev : List DirectReadEntry := []
  for entry in st.prefixEntries.reverse do
    let some (val', hKept) ← buildKeptRead st.count bTy st.delta entry.val
      | throwError "marginalize: network grow could not preserve read{indentExpr entry.val}"
    hReads := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.GrownReads.cons)
      #[mkNatLit st.count, bTy, st.delta, curGamma, entry.ty, entry.val, val',
        curReads, curReads', hKept, hReads]
    curReads := mkReadsCons st.delta nodesSingletonCtx curGamma entry.ty entry.val curReads
    curReads' := mkReadsCons nextDelta nodesSingletonCtx curGamma entry.ty val' curReads'
    curGamma := mkConsCtx entry.ty curGamma
    newEntriesRev := { ty := entry.ty, val := val' } :: newEntriesRev
  return (newEntriesRev, curReads', hReads)

private meta def buildWeakenedReads (gamma0 delta ending bTy : Expr)
    (entries : List DirectReadEntry) : MetaM (List DirectReadEntry × Expr × Expr) := do
  let nextDelta := mkConsCtx bTy delta
  let nextEnding := mkSuffixCons gamma0 delta bTy ending
  let rho := mkApp2 (mkConst ``Renaming.weaken) delta bTy
  let shiftVar := fun ty w => mkVarTail delta ty bTy w
  let mut curGamma := gamma0
  let mut curReads := mkReadsSame delta nodesSingletonCtx gamma0 ending
  let mut curReads' := mkReadsSame nextDelta nodesSingletonCtx gamma0 nextEnding
  let mut hWeak := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.WeakenedReads.same)
    #[bTy, delta, gamma0, ending]
  let mut newEntriesRev : List DirectReadEntry := []
  for entry in entries.reverse do
    let some (val', hShift) ← buildShiftRead delta nextDelta rho shiftVar entry.val
      | throwError "marginalize: network could not weaken read{indentExpr entry.val}"
    hWeak := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.WeakenedReads.cons)
      #[bTy, delta, curGamma, entry.ty, entry.val, val', curReads, curReads', hShift, hWeak]
    curReads := mkReadsCons delta nodesSingletonCtx curGamma entry.ty entry.val curReads
    curReads' := mkReadsCons nextDelta nodesSingletonCtx curGamma entry.ty val' curReads'
    curGamma := mkConsCtx entry.ty curGamma
    newEntriesRev := { ty := entry.ty, val := val' } :: newEntriesRev
  return (newEntriesRev, curReads', hWeak)

private meta def buildWeakenedReads₂ (st : DirectState) (b1Ty b2Ty : Expr) :
    MetaM (List DirectReadEntry × Expr × Expr) := do
  let d1 := mkConsCtx b2Ty st.delta
  let nextDelta := mkConsCtx b1Ty d1
  let nextEnding := mkSuffixCons st.gamma0 d1 b1Ty (mkSuffixCons st.gamma0 st.delta b2Ty st.ending)
  let rho := mkApp3 (mkConst ``RePPL.Inference.Marginal.Network.Direct.weakenTwo) b1Ty b2Ty st.delta
  let shiftVar := fun ty w => mkVarTail d1 ty b1Ty (mkVarTail st.delta ty b2Ty w)
  let mut curGamma := st.gamma0
  let mut curReads := mkReadsSame st.delta nodesSingletonCtx st.gamma0 st.ending
  let mut curReads' := mkReadsSame nextDelta nodesSingletonCtx st.gamma0 nextEnding
  let mut hWeak := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.WeakenedReads₂.same)
    #[b1Ty, b2Ty, st.delta, st.gamma0, st.ending]
  let mut newEntriesRev : List DirectReadEntry := []
  for entry in st.prefixEntries.reverse do
    let some (val', hShift) ← buildShiftRead st.delta nextDelta rho shiftVar entry.val
      | throwError "marginalize: network absorb could not weaken read{indentExpr entry.val}"
    hWeak := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.WeakenedReads₂.cons)
      #[b1Ty, b2Ty, st.delta, curGamma, entry.ty, entry.val, val', curReads, curReads', hShift, hWeak]
    curReads := mkReadsCons st.delta nodesSingletonCtx curGamma entry.ty entry.val curReads
    curReads' := mkReadsCons nextDelta nodesSingletonCtx curGamma entry.ty val' curReads'
    curGamma := mkConsCtx entry.ty curGamma
    newEntriesRev := { ty := entry.ty, val := val' } :: newEntriesRev
  return (newEntriesRev, curReads', hWeak)

private meta def buildReadsMatchSuffix (st : DirectState) : Expr := Id.run do
  let mut curGamma := st.gamma0
  let mut curSb := mkSuffixRefl st.gamma0
  let mut curReads := mkReadsSame st.delta nodesSingletonCtx st.gamma0 st.ending
  let mut h := mkApp3 (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadsMatchSuffix.refl)
    st.gamma0 st.delta st.ending
  for entry in st.prefixEntries.reverse do
    h := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.ReadsMatchSuffix.cons)
      #[st.gamma0, st.delta, curGamma, entry.ty, curSb, st.ending, entry.val, curReads, h]
    curSb := mkSuffixCons st.gamma0 curGamma entry.ty curSb
    curReads := mkReadsCons st.delta nodesSingletonCtx curGamma entry.ty entry.val curReads
    curGamma := mkConsCtx entry.ty curGamma
  return h

private meta def matchBind? (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let (head, core, _) ← sourceForm e
  unless head == "bind" do return none
  let args := core.getAppArgs
  if args.size == 7 then
    return some (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!)
  return none

private meta def matchLift? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (head, core, _) ← sourceForm e
  unless head == "lift" do return none
  let args := core.getAppArgs
  if args.size == 3 then return some (args[0]!, args[1]!, args[2]!)
  return none

private meta def matchRet? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (head, core, _) ← sourceForm e
  unless head == "ret" do return none
  let args := core.getAppArgs
  if args.size == 3 then return some (args[0]!, args[1]!, args[2]!)
  return none

private meta def matchFoldM? (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let (head, core, _) ← sourceForm e
  unless head == "foldM" do return none
  let args := core.getAppArgs
  if args.size == 7 then
    return some (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!)
  return none

private meta def matchNormalArgs? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let core := e.consumeMData
  match core.getAppFnArgs with
  | (``Phrase.call, #[_, _, _, callee, assign]) =>
      if callee.consumeMData.isConstOf ``RePPL.Distributions.Prelude.Normal.normal then
        match assign.consumeMData.getAppFnArgs with
        | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[_, _, _, scale, rest1]) =>
            match rest1.consumeMData.getAppFnArgs with
            | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[_, _, _, mean, _]) =>
                return some (true, mean, scale)
            | _ => return none
        | _ => return none
      else return none
  | (``Phrase.subst, #[_, _, callee, _, sub]) =>
      if callee.consumeMData.isConstOf ``RePPL.Distributions.Prelude.Normal.normal then
        match sub.consumeMData.getAppFnArgs with
        | (``RePPL.Inference.Marginal.Frame.Call.call₂, #[_, _, _, mean, scale]) =>
            return some (false, mean, scale)
        | _ => return none
      else return none
  | _ => return none

private meta def matchScoreNormalDensity? (e : Expr) :
    MetaM (Option (Bool × Expr × Expr × Expr × Expr)) := do
  let (head, core, _) ← sourceForm e
  unless head == "score" do return none
  let weight := (core.getAppArgs[1]!).consumeMData
  let (widens, inner) ← match weight.getAppFnArgs with
    | (``Phrase.unary, #[_, _, _, op, inner]) =>
        match op.consumeMData.getAppFnArgs with
        | (``UnaryOp.widen, #[_, _, le]) => pure (le, inner)
        | _ => return none
    | (``Phrase.widen, #[_, _, _, le, inner]) => pure (le, inner)
    | (``Val.widen, #[_, _, _, le, inner]) => pure (le, inner)
    | _ => return none
  let innerCore := inner.consumeMData
  match innerCore.getAppFnArgs with
  | (``Phrase.call, #[_, _, _, callee, assign]) =>
      if callee.consumeMData.isConstOf ``RePPL.Distributions.Normal.Likelihood.normalDensity then
        match assign.consumeMData.getAppFnArgs with
        | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[_, _, _, obs, rest1]) =>
            match rest1.consumeMData.getAppFnArgs with
            | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[_, _, _, noise, rest2]) =>
                match rest2.consumeMData.getAppFnArgs with
                | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[_, _, _, mean, _]) =>
                    return some (true, widens, mean, noise, obs)
                | _ => return none
            | _ => return none
        | _ => return none
      else return none
  | (``Phrase.subst, #[_, _, callee, _, sub]) =>
      if callee.consumeMData.isConstOf ``RePPL.Distributions.Normal.Likelihood.normalDensity then
        match sub.consumeMData.getAppFnArgs with
        | (``RePPL.Inference.Marginal.Frame.Call.call₃, #[_, _, _, _, mean, noise, obs]) =>
            return some (false, widens, mean, noise, obs)
        | _ => return none
      else return none
  | _ => return none

private meta partial def flattenLinearScript : Script → MetaM (List Rule)
  | .block body | .lift body => flattenLinearScript body
  | .steps rules => return rules
  | .seq first rest => return (← flattenLinearScript first) ++ (← flattenLinearScript rest)
  | .loop _ _ => throwError "marginalize: unexpected nested loop in network script"
  | .branch _ _ => throwError "marginalize: unexpected branch in network script"

private meta partial def unwrapLoop? : Script → Option (Script × Script)
  | .block body | .lift body => unwrapLoop? body
  | .loop initial turn => some (initial, turn)
  | _ => none

private meta partial def splitTopLoop? : Script → Option (Script × Script × Option Script)
  | .block body | .lift body => splitTopLoop? body
  | .loop initial turn => some (initial, turn, none)
  | .seq (.block inner) rest => splitTopLoop? (.seq inner rest)
  | .seq (.lift inner) rest => splitTopLoop? (.seq inner rest)
  | .seq (.seq a b) rest => splitTopLoop? (.seq a (.seq b rest))
  | .seq first rest =>
      match unwrapLoop? first with
      | some (initial, turn) => some (initial, turn, some rest)
      | none => none
  | _ => none

private meta def directReturn (st : DirectState) (into : Bool) (targetUnpack? : Option (Expr × Expr))
    (sourceCode : Expr) : MetaM DirectResult := do
  let (liftedRet, retCode) ← match ← matchLift? sourceCode with
    | some (_, _, inner) => pure (true, inner)
    | none => pure (false, sourceCode)
  let some (_, outTy, value) ← matchRet? retCode
    | throwError "marginalize: network return expected ret{indentExpr sourceCode}"
  let some (valRead, hMatch) ← buildReadVal st.delta st.gamma st.reads value
    | throwError "marginalize: network return could not read value{indentExpr value}"
  let targetDelta := mkConsCtx rowsTy st.gamma0
  let some (targetRead, hLatent) ← buildLatentOnly st.delta targetDelta valRead
    | throwError "marginalize: network return value is not latent-only{indentExpr valRead}"
  let hSuffix := buildReadsMatchSuffix st
  let residual := mkApp3 (mkConst ``Code.ret) st.delta rowsTy st.place
  let isTriv :=
    match st.place.consumeMData.getAppFnArgs with
    | (``Phrase.var, #[_, _, v]) => v.consumeMData.isAppOf ``Var.head
    | _ => false
  let afterDelta := targetDelta
  let afterGamma := mkConsCtx outTy st.gamma0
  let afterPlace := mkPhraseVar afterDelta rowsTy (mkVarHead st.gamma0 rowsTy)
  let afterTail := mkReadsSame afterDelta nodesSingletonCtx st.gamma0
    (mkSuffixCons st.gamma0 st.gamma0 rowsTy (mkSuffixRefl st.gamma0))
  if into then
    let finalTargetRead := match targetUnpack? with
      | some (_, uPlaces) => uPlaces
      | none => targetRead
    let afterReads := mkReadsCons afterDelta nodesSingletonCtx st.gamma0 outTy finalTargetRead afterTail
    let after := mkNetFrame afterDelta afterGamma st.count afterPlace afterReads
    let stepConst :=
      if liftedRet then ``RePPL.Inference.Marginal.Network.Direct.J.networkReturnIntoLift
      else ``RePPL.Inference.Marginal.Network.Direct.J.networkReturnInto
    let pf := mkAppN (mkConst stepConst)
      #[mkNatLit st.count, st.gamma, st.gamma0, st.delta, outTy,
        st.sourceBase, st.residualBase, st.place, st.reads,
        value, valRead, targetRead, hMatch, hLatent, hSuffix]
    return {
      finalCount := st.count, resGrade := probGrade, residual,
      retVal := finalTargetRead, after, proof := pf, isTrivialRet := isTriv
    }
  else if let some (uTerm, _) ← parseUnpackTerm st.count valRead then
    let unpackVal := mkApp5 (mkConst ``UnpackTerm.unpack)
      (mkNatLit st.count) (mkConsCtx nodesTy afterDelta) (mkVarHead afterDelta nodesTy) outTy uTerm
    let afterReads := mkReadsCons afterDelta nodesSingletonCtx st.gamma0 outTy unpackVal afterTail
    let after := mkNetFrame afterDelta afterGamma st.count afterPlace afterReads
    let stepConst :=
      if liftedRet then ``RePPL.Inference.Marginal.Network.Direct.J.networkReturnFinalLift
      else ``RePPL.Inference.Marginal.Network.Direct.J.networkReturnFinal
    let pf := mkAppN (mkConst stepConst)
      #[mkNatLit st.count, st.gamma, st.gamma0, st.delta, outTy,
        st.sourceBase, st.residualBase, st.place, st.reads,
        value, valRead, uTerm, hMatch, hLatent, hSuffix]
    return {
      finalCount := st.count, resGrade := probGrade, residual,
      retVal := unpackVal, after, proof := pf, isTrivialRet := isTriv
    }
  else
    let afterReads := mkReadsCons afterDelta nodesSingletonCtx st.gamma0 outTy targetRead afterTail
    let after := mkNetFrame afterDelta afterGamma st.count afterPlace afterReads
    let stepConst :=
      if liftedRet then ``RePPL.Inference.Marginal.Network.Direct.J.networkReturnIntoLift
      else ``RePPL.Inference.Marginal.Network.Direct.J.networkReturnInto
    let pf := mkAppN (mkConst stepConst)
      #[mkNatLit st.count, st.gamma, st.gamma0, st.delta, outTy,
        st.sourceBase, st.residualBase, st.place, st.reads,
        value, valRead, targetRead, hMatch, hLatent, hSuffix]
    return {
      finalCount := st.count, resGrade := probGrade, residual,
      retVal := targetRead, after, proof := pf, isTrivialRet := isTriv
    }

private meta def directPruneThin (st : DirectState) (keep drop : Nat)
    (decisions : Array (DirectReadEntry × Option (Expr × Expr)))
    (srcG outTy nextDelta nextPlace retDrop sourceCode : Expr)
    (recurse : DirectState → Expr → MetaM DirectResult) : MetaM DirectResult := do
  let mut curSrc := st.gamma0
  let mut curTgt := st.gamma0
  let mut thin := mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.refl) st.gamma0
  let mut sb := mkSuffixRefl st.gamma0
  let mut sb' := mkSuffixRefl st.gamma0
  let mut suffixEq := mkApp (mkConst ``dropThin_var_refl_suffix) st.gamma0
  let mut curReadsSrc := mkReadsSame st.delta nodesSingletonCtx st.gamma0 st.ending
  let mut curReadsSel := curReadsSrc
  let mut hSel := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.SelectReads.refl)
    #[st.delta, nodesSingletonCtx, st.gamma0, curReadsSrc]
  let mut curReadsCut := curReadsSel
  let mut hCut := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutReads.same)
    #[mkNatLit drop, st.delta, st.gamma0, st.ending]
  let mut cutEntriesRev : List DirectReadEntry := []
  for idx in [0:decisions.size] do
    let (entry, cut?) := decisions[decisions.size - 1 - idx]!
    let nextSrc := mkConsCtx entry.ty curSrc
    let nextSb := mkSuffixCons st.gamma0 curSrc entry.ty sb
    let nextReadsSrc := mkReadsCons st.delta nodesSingletonCtx curSrc entry.ty entry.val curReadsSrc
    match cut? with
    | some (cutVal, hCutEntry) =>
        let nextTgt := mkConsCtx entry.ty curTgt
        let nextThin := mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep) curSrc curTgt entry.ty thin
        let nextSb' := mkSuffixCons st.gamma0 curTgt entry.ty sb'
        suffixEq := mkAppN (mkConst ``dropThin_var_keep_suffix)
          #[entry.ty, st.gamma0, curSrc, curTgt, thin, sb', sb, suffixEq]
        hSel := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.SelectReads.keep)
          #[st.delta, nodesSingletonCtx, curSrc, curTgt, entry.ty, thin, entry.val,
            curReadsSrc, curReadsSel, hSel]
        hCut := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutReads.cons)
          #[mkNatLit drop, st.delta, curTgt, entry.ty, entry.val, cutVal,
            curReadsSel, curReadsCut, hCutEntry, hCut]
        curReadsSel := mkReadsCons st.delta nodesSingletonCtx curTgt entry.ty entry.val curReadsSel
        curReadsCut := mkReadsCons st.delta nodesSingletonCtx curTgt entry.ty cutVal curReadsCut
        curTgt := nextTgt
        thin := nextThin
        sb' := nextSb'
        cutEntriesRev := { ty := entry.ty, val := cutVal } :: cutEntriesRev
    | none =>
        let nextThin := mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.drop) curSrc curTgt entry.ty thin
        suffixEq := mkAppN (mkConst ``dropThin_var_drop_suffix)
          #[entry.ty, st.gamma0, curSrc, curTgt, thin, sb', sb, suffixEq]
        hSel := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.SelectReads.drop)
          #[st.delta, nodesSingletonCtx, curSrc, curTgt, entry.ty, thin, entry.val,
            curReadsSrc, curReadsSel, hSel]
        thin := nextThin
    curSrc := nextSrc
    sb := nextSb
    curReadsSrc := nextReadsSrc
  let some (sourceCode', dropsM) ← RePPL.Ch.Surface.Strengthen.dropsCertificate? thin sourceCode
    | throwError "marginalize: network prune could not drop unused reads from{indentExpr sourceCode}"
  let (weakEntries, readsWeak, hWeak) ←
    buildWeakenedReads st.gamma0 st.delta st.ending rowsTy cutEntriesRev
  let nextSt : DirectState := {
    count := keep
    gamma0 := st.gamma0
    delta0 := st.delta0
    gamma := curTgt
    delta := nextDelta
    sourceBase := sb'
    residualBase := mkSuffixCons st.delta0 st.delta rowsTy st.residualBase
    place := nextPlace
    reads := readsWeak
    prefixEntries := weakEntries
    ending := mkSuffixCons st.gamma0 st.delta rowsTy st.ending
  }
  let inner ← recurse nextSt sourceCode'
  let residual := mkAppN (mkConst ``Code.bind)
    #[st.delta, rowsTy, rowsTy, probGrade, inner.resGrade, retDrop, inner.residual]
  let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.J.networkPrune)
    #[mkNatLit keep, mkNatLit drop, st.gamma, curTgt, st.gamma0, st.delta, st.delta0,
      outTy, rowsTy, srcG, inner.resGrade, st.sourceBase, sb', st.residualBase,
      st.place, st.reads, curReadsSel, curReadsCut, readsWeak,
      thin, suffixEq, sourceCode, sourceCode', dropsM, hSel, hCut, hWeak,
      inner.residual, inner.after, inner.proof]
  return { inner with residual, proof := pf, isTrivialRet := false }

private meta def directPruneNoThin (st : DirectState) (keep drop : Nat)
    (decisions : Array (DirectReadEntry × Option (Expr × Expr)))
    (srcG outTy nextDelta nextPlace retDrop sourceCode : Expr)
    (recurse : DirectState → Expr → MetaM DirectResult) : MetaM DirectResult := do
  let mut curGamma := st.gamma0
  let mut curReads := mkReadsSame st.delta nodesSingletonCtx st.gamma0 st.ending
  let mut curReadsCut := curReads
  let mut hCut := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutReads.same)
    #[mkNatLit drop, st.delta, st.gamma0, st.ending]
  let mut cutEntriesRev : List DirectReadEntry := []
  for idx in [0:decisions.size] do
    let (entry, some (cutVal, hCutEntry)) := decisions[decisions.size - 1 - idx]!
      | throwError "marginalize: internal error in network prune"
    hCut := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.CutReads.cons)
      #[mkNatLit drop, st.delta, curGamma, entry.ty, entry.val, cutVal,
        curReads, curReadsCut, hCutEntry, hCut]
    curReads := mkReadsCons st.delta nodesSingletonCtx curGamma entry.ty entry.val curReads
    curReadsCut := mkReadsCons st.delta nodesSingletonCtx curGamma entry.ty cutVal curReadsCut
    curGamma := mkConsCtx entry.ty curGamma
    cutEntriesRev := { ty := entry.ty, val := cutVal } :: cutEntriesRev
  let (weakEntries, readsWeak, hWeak) ←
    buildWeakenedReads st.gamma0 st.delta st.ending rowsTy cutEntriesRev
  let nextSt : DirectState := {
    count := keep
    gamma0 := st.gamma0
    delta0 := st.delta0
    gamma := st.gamma
    delta := nextDelta
    sourceBase := st.sourceBase
    residualBase := mkSuffixCons st.delta0 st.delta rowsTy st.residualBase
    place := nextPlace
    reads := readsWeak
    prefixEntries := weakEntries
    ending := mkSuffixCons st.gamma0 st.delta rowsTy st.ending
  }
  let inner ← recurse nextSt sourceCode
  let residual := mkAppN (mkConst ``Code.bind)
    #[st.delta, rowsTy, rowsTy, probGrade, inner.resGrade, retDrop, inner.residual]
  let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.J.networkPruneNoThin)
    #[mkNatLit keep, mkNatLit drop, st.gamma, st.gamma0, st.delta, st.delta0,
      outTy, rowsTy, srcG, inner.resGrade, st.sourceBase, st.residualBase,
      st.place, st.reads, curReadsCut, readsWeak, hCut, hWeak,
      sourceCode, inner.residual, inner.after, inner.proof]
  return { inner with residual, proof := pf, isTrivialRet := false }

private meta def directScore (st : DirectState) (firstCode : Expr) : MetaM (Expr × Name × Array Expr) := do
  let some (isCall, widens, mean, noise, obs) ← matchScoreNormalDensity? firstCode
    | throwError "marginalize: network absorb expected normalDensity score{indentExpr firstCode}"
  let frame := mkNetFrame st.delta st.gamma st.count st.place st.reads
  let univ ← mkUnivRegion st.delta
  let indexExpr := mkVarHead nilTyCtx nodesTy
  let readingExpr := mkPhraseVar (mkConsCtx nodesTy st.delta) nodesTy (mkVarHead st.delta nodesTy)
  let some (noise', hNoise) ← buildResidualOf st.gamma st.delta frame st.reads nodesSingletonCtx 1 noise
    | throwError "marginalize: network absorb could not read residual noise{indentExpr noise}"
  let observed ← buildResidualOf st.gamma st.delta frame st.reads nodesSingletonCtx 1 obs
  let (reading, obs') := match observed with
    | some (obs', _) => (mean, obs')
    | none =>
      (mkAppN (mkConst ``Phrase.binary)
        #[st.gamma, realAllTy, realAllTy, realAllTy, mkConst ``BinaryOp.sub, mean, obs],
       mkApp (mkConst ``realZero) st.delta)
  let some (offset', offsetSafe, coeffsTerm, rowPf) ←
      buildRowAt st.gamma st.delta univ frame st.reads nodesSingletonCtx indexExpr readingExpr 1 reading
    | throwError "marginalize: network absorb could not extract affine row for{indentExpr reading}"
  let updCall := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.rowsUpdateCall)
    #[st.delta, mkNatLit st.count, st.place, offset', coeffsTerm.expr, noise', obs']
  match observed with
  | some (_, hObs) =>
    let decl := if isCall then ``RePPL.Inference.Marginal.Network.Direct.J.networkAbsorbCall
      else ``RePPL.Inference.Marginal.Network.Direct.J.networkAbsorb
    return (updCall, decl,
      #[mean, obs, noise, offset', obs', coeffsTerm.expr, noise', widens, rowPf, hNoise, hObs])
  | none => do
    let scored := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.scores_difference)
      #[st.gamma, st.delta, frame, obs, mean, noise, readingExpr,
        offset', coeffsTerm.expr, noise', widens, hNoise, rowPf]
    let scored ← if isCall then
        mkAppM ``RePPL.Inference.Marginal.Network.Direct.normalDensity_call_scores #[scored]
      else pure scored
    let type ← inferType scored
    let weight := type.getArg! (type.getAppNumArgs - 4)
    let noiseSafe ← mkAppM ``ResidualOf.resSafe #[hNoise]
    return (updCall, ``RePPL.Inference.Marginal.Network.Direct.J.networkScore,
      #[weight, offset', obs', coeffsTerm.expr, noise', offsetSafe, coeffsTerm.safe,
        noiseSafe, mkApp (mkConst ``realZero_safe) st.delta, scored])

private meta partial def directBlock (st? : Option DirectState) (gamma0 delta0 : Expr) (into : Bool)
    (targetUnpack? : Option (Expr × Expr)) (sourceCode : Expr) (rules : List Rule) :
    MetaM DirectResult := do
  if let some (_, _, innerCode) ← matchLift? sourceCode then
    if (← matchRet? innerCode).isNone then
      let innerRes ← directBlock st? gamma0 delta0 into targetUnpack? innerCode rules
      let liftedPf ← mkAppM ``RePPL.Inference.Marginal.Frame.Leaves.J.lift #[innerRes.proof]
      return { innerRes with proof := liftedPf }
  match rules with
  | .network count :: more =>
      if st?.isSome then
        throwError "marginalize: network already initialized in block"
      let sb := mkSuffixRefl gamma0
      let rb := mkSuffixRefl delta0
      let ending := mkSuffixRefl gamma0
      let place := mkApp2 (mkConst ``spare) delta0 (mkNatLit count)
      let reads := mkReadsSame delta0 nodesSingletonCtx gamma0 ending
      let nextSt : DirectState := {
        count, gamma0, delta0, gamma := gamma0, delta := delta0,
        sourceBase := sb, residualBase := rb, place, reads, prefixEntries := [], ending
      }
      let inner ← directBlock (some nextSt) gamma0 delta0 into targetUnpack? sourceCode more
      let srcTy ← whnfR (← inferType sourceCode)
      let srcJudg ← whnfR srcTy.appArg!
      let srcG := srcJudg.getArg! 0
      let outTy := srcJudg.getArg! 1
      let pf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.J.networkStartSame)
        #[mkNatLit count, gamma0, gamma0, delta0, delta0, outTy, rowsTy, srcG, inner.resGrade,
          sb, rb, ending, sourceCode, inner.residual, inner.after, inner.proof]
      return { inner with proof := pf }
  | .grow node :: more =>
      let some st := st? | throwError "marginalize: network grow before network start"
      unless st.count == node do
        throwError "marginalize: network grow expects node {st.count}, got {node}"
      let some (_, _, outTy, _, rightG, firstCode, restCode) ← matchBind? sourceCode
        | do
          let refines ← mkAppM ``RePPL.Ch.Meaning.Rewrite.bind_return_lawRefines #[sourceCode]
          let expanded := (← inferType refines).appFn!.appArg!
          let inner ← directBlock st? gamma0 delta0 into targetUnpack? expanded rules
          let proof ← mkAppM ``RePPL.Inference.Marginal.Frame.Leaves.J.refineSource #[inner.proof, refines]
          return { inner with proof }
      let (liftedFirst, normalCode) ← match ← matchLift? firstCode with
        | some (_, _, inner) => pure (true, inner)
        | none => pure (false, firstCode)
      let some (isCall, mean, scale) ← matchNormalArgs? normalCode
        | throwError "marginalize: network grow expected normal draw{indentExpr normalCode}"
      let frame := mkNetFrame st.delta st.gamma st.count st.place st.reads
      let univ ← mkUnivRegion st.delta
      let indexExpr := mkVarHead nilTyCtx nodesTy
      let readingExpr := mkPhraseVar (mkConsCtx nodesTy st.delta) nodesTy (mkVarHead st.delta nodesTy)
      let some (offset', _, coeffsTerm, rowPf) ←
          buildRowAt st.gamma st.delta univ frame st.reads nodesSingletonCtx indexExpr readingExpr 1 mean
        | throwError "marginalize: network grow could not extract affine row for{indentExpr mean}"
      let some (scale', hScale) ← buildResidualOf st.gamma st.delta frame st.reads nodesSingletonCtx 1 scale
        | throwError "marginalize: network grow could not read residual scale{indentExpr scale}"
      let (grownEntries, grownReads, hReads) ← buildGrownReads st rowsPairTy
      let nextDelta := mkConsCtx rowsPairTy st.delta
      let nextGamma := mkConsCtx realAllTy st.gamma
      let nextPlace := mkApp4 (mkConst ``Phrase.projectFirst) nextDelta rowsTy rowsTy
        (mkPhraseVar nextDelta rowsPairTy (mkVarHead st.delta rowsPairTy))
      let newHeadRead := mkPlaceAt (mkConsCtx nodesTy nextDelta) st.count (mkVarHead nextDelta nodesTy)
      let nextReads := mkReadsCons nextDelta nodesSingletonCtx st.gamma realAllTy newHeadRead grownReads
      let nextSt : DirectState := {
        count := st.count + 1
        gamma0 := st.gamma0
        delta0 := st.delta0
        gamma := nextGamma
        delta := nextDelta
        sourceBase := mkSuffixCons st.gamma0 st.gamma realAllTy st.sourceBase
        residualBase := mkSuffixCons st.delta0 st.delta rowsPairTy st.residualBase
        place := nextPlace
        reads := nextReads
        prefixEntries := { ty := realAllTy, val := newHeadRead } :: grownEntries
        ending := mkSuffixCons st.gamma0 st.delta rowsPairTy st.ending
      }
      let inner ← directBlock (some nextSt) gamma0 delta0 into targetUnpack? restCode more
      let growCall := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.growRowsCall)
        #[st.delta, mkNatLit st.count, st.place, offset', coeffsTerm.expr, scale']
      let retGrow := mkApp3 (mkConst ``Code.ret) st.delta rowsPairTy growCall
      let residual := mkAppN (mkConst ``Code.bind)
        #[st.delta, rowsPairTy, rowsTy, probGrade, inner.resGrade, retGrow, inner.residual]
      let stepConst :=
        match isCall, liftedFirst with
        | true, true => ``RePPL.Inference.Marginal.Network.Direct.J.networkGrowCallLift
        | true, false => ``RePPL.Inference.Marginal.Network.Direct.J.networkGrowCall
        | false, true => ``RePPL.Inference.Marginal.Network.Direct.J.networkGrowLift
        | false, false => ``RePPL.Inference.Marginal.Network.Direct.J.networkGrow
      let pf := mkAppN (mkConst stepConst)
        #[mkNatLit st.count, st.gamma, st.gamma0, st.delta, st.delta0, outTy, rowsTy,
          rightG, inner.resGrade, st.sourceBase, st.residualBase, st.place, st.reads, grownReads,
          mean, scale, offset', coeffsTerm.expr, scale', rowPf, hScale, hReads,
          restCode, inner.residual, inner.after, inner.proof]
      return { inner with residual, proof := pf, isTrivialRet := false }
  | .absorbRow count :: more =>
      let some st := st? | throwError "marginalize: network absorb before network start"
      unless st.count == count do
        throwError "marginalize: network absorb expects {st.count} nodes, got {count}"
      let some (_, _, outTy, _, rightG, firstCode, restCode) ← matchBind? sourceCode
        | throwError "marginalize: network absorb expected bind{indentExpr sourceCode}"
      let (updCall, step, args) ← directScore st firstCode
      let (weakEntries, weakReads, hReads) ← buildWeakenedReads₂ st unitTy updPairTy
      let d1 := mkConsCtx updPairTy st.delta
      let nextDelta := mkConsCtx unitTy d1
      let nextGamma := mkConsCtx unitTy st.gamma
      let updVarInNext := mkVarTail d1 updPairTy unitTy (mkVarHead st.delta updPairTy)
      let nextPlace := mkApp4 (mkConst ``Phrase.projectSecond) nextDelta realNonnegTy rowsTy
        (mkPhraseVar nextDelta updPairTy updVarInNext)
      let unitVal := mkApp (mkConst ``Phrase.unit) (mkConsCtx nodesTy nextDelta)
      let nextReads := mkReadsCons nextDelta nodesSingletonCtx st.gamma unitTy unitVal weakReads
      let nextSt : DirectState := {
        count := st.count
        gamma0 := st.gamma0
        delta0 := st.delta0
        gamma := nextGamma
        delta := nextDelta
        sourceBase := mkSuffixCons st.gamma0 st.gamma unitTy st.sourceBase
        residualBase := mkSuffixCons st.delta0 d1 unitTy (mkSuffixCons st.delta0 st.delta updPairTy st.residualBase)
        place := nextPlace
        reads := nextReads
        prefixEntries := { ty := unitTy, val := unitVal } :: weakEntries
        ending := mkSuffixCons st.gamma0 d1 unitTy (mkSuffixCons st.gamma0 st.delta updPairTy st.ending)
      }
      let inner ← directBlock (some nextSt) gamma0 delta0 into targetUnpack? restCode more
      let retUpd := mkApp3 (mkConst ``Code.ret) st.delta updPairTy updCall
      let scoreWt := mkApp4 (mkConst ``Phrase.projectFirst) d1 realNonnegTy rowsTy
        (mkPhraseVar d1 updPairTy (mkVarHead st.delta updPairTy))
      let scoreCode := mkApp2 (mkConst ``Phrase.score) d1 scoreWt
      let innerScoreBind := mkAppN (mkConst ``Code.bind)
        #[d1, unitTy, rowsTy, sfinGrade, inner.resGrade, scoreCode, inner.residual]
      let residual := mkAppN (mkConst ``Code.bind)
        #[st.delta, updPairTy, rowsTy, probGrade, sfinGrade, retUpd, innerScoreBind]
      let inputs := #[mkNatLit st.count, st.gamma, st.gamma0, st.delta, st.delta0, outTy, rowsTy,
        rightG, inner.resGrade, st.sourceBase, st.residualBase, st.place, st.reads, weakReads]
      let applyRow := mkAppN (mkAppN (mkConst step) inputs) args
      let pf := mkAppN applyRow #[hReads, restCode, inner.residual, inner.after, inner.proof]
      return { inner with resGrade := sfinGrade, residual, proof := pf, isTrivialRet := false }
  | .newest keep drop :: more =>
      let some st := st? | throwError "marginalize: network newest before network start"
      unless st.count == keep + drop do
        throwError "marginalize: network prune expects {keep} + {drop} nodes, got {st.count}"
      let mut decisions : Array (DirectReadEntry × Option (Expr × Expr)) := #[]
      let mut anyDrop := false
      for entry in st.prefixEntries do
        match ← buildCutRead drop st.delta entry.val with
        | some cutRes => decisions := decisions.push (entry, some cutRes)
        | none =>
            anyDrop := true
            decisions := decisions.push (entry, none)
      let srcTy ← whnfR (← inferType sourceCode)
      let srcJudg ← whnfR srcTy.appArg!
      let srcG := srcJudg.getArg! 0
      let outTy := srcJudg.getArg! 1
      let nextDelta := mkConsCtx rowsTy st.delta
      let nextPlace := mkPhraseVar nextDelta rowsTy (mkVarHead st.delta rowsTy)
      let dropCall := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.dropRowsCall)
        #[st.delta, mkNatLit keep, mkNatLit drop, st.place]
      let retDrop := mkApp3 (mkConst ``Code.ret) st.delta rowsTy dropCall
      let recurse := fun nextSt nextCode =>
        directBlock (some nextSt) gamma0 delta0 into targetUnpack? nextCode more
      if anyDrop then
        directPruneThin st keep drop decisions srcG outTy nextDelta nextPlace retDrop sourceCode recurse
      else
        directPruneNoThin st keep drop decisions srcG outTy nextDelta nextPlace retDrop sourceCode recurse
  | .alias :: more =>
      let some st := st? | throwError "marginalize: network alias before network start"
      if let some (_, aTy, outTy, _, rightG, firstCode, restCode) ← matchBind? sourceCode then
        let (liftedFirst, retCode) ← match ← matchLift? firstCode with
          | some (_, _, inner) => pure (true, inner)
          | none => pure (false, firstCode)
        let some (_, _, value) ← matchRet? retCode
          | throwError "marginalize: network alias expected ret{indentExpr retCode}"
        let some (valRead, hMatch) ← buildReadVal st.delta st.gamma st.reads value
          | throwError "marginalize: network alias could not read value{indentExpr value}"
        let nextSt : DirectState := {
          st with
          gamma := mkConsCtx aTy st.gamma
          sourceBase := mkSuffixCons st.gamma0 st.gamma aTy st.sourceBase
          reads := mkReadsCons st.delta nodesSingletonCtx st.gamma aTy valRead st.reads
          prefixEntries := { ty := aTy, val := valRead } :: st.prefixEntries
        }
        let inner ← directBlock (some nextSt) gamma0 delta0 into targetUnpack? restCode more
        let cells := mkNetCells st.delta st.count st.place
        let stepConst :=
          if liftedFirst then ``RePPL.Inference.Marginal.Network.Direct.J.networkLetAliasLift
          else ``RePPL.Inference.Marginal.Network.Direct.J.networkLetAlias
        let pf := mkAppN (mkConst stepConst)
          #[st.gamma, st.gamma0, st.delta, st.delta0, nodesSingletonCtx, aTy, outTy, rowsTy,
            rightG, inner.resGrade, st.sourceBase, st.residualBase, cells, st.reads,
            value, valRead, hMatch, restCode, inner.residual, inner.after, inner.proof]
        return { inner with proof := pf }
      else
        unless more.isEmpty do
          throwError "marginalize: unexpected trailing rules after return in network block"
        directReturn st into targetUnpack? sourceCode
  | [] =>
      let some st := st? | throwError "marginalize: empty network block without start"
      directReturn st into targetUnpack? sourceCode
  | _ :: _ =>
      throwError "marginalize: unsupported scalar rule in network script"

private meta structure DirectLoopResult where
  keep : Nat
  stateTy : Expr
  uTerm : Expr
  uPlacesLoop : Expr
  loopGrade : Expr
  loopRes : Expr
  invFrame : Expr
  proof : Expr

private meta def directLoop (gamma0 sourceCode : Expr) (initial turn : Script) :
    MetaM DirectLoopResult := do
  let (lifted, foldCode) ← match ← matchLift? sourceCode with
    | some (_, _, inner) => pure (true, inner)
    | none => pure (false, sourceCode)
  let some (_, elemTy, stateTy, srcGrade, initCode, stepCode, rowsVal) ← matchFoldM? foldCode
    | throwError "marginalize: expected loop matching plan, got{indentExpr sourceCode}"
  let shape ← shapeOf stateTy
  let keep := shape.size
  let loopDelta := mkConsCtx rowsTy gamma0
  let eachDelta := mkConsCtx elemTy loopDelta
  let (uTerm, _, uPlacesLoop) ← shapeToUnpackTerm keep 0 (mkConsCtx nodesTy loopDelta) shape
  let (_, _, uPlacesEach) ← shapeToUnpackTerm keep 0 (mkConsCtx nodesTy eachDelta) shape
  let frameSame := mkApp (mkConst ``Frame.same) gamma0
  let readsSame := mkReadsSame gamma0 nilTyCtx gamma0 (mkSuffixRefl gamma0)
  let some (rowsVal', hRows) ← buildResidualOf gamma0 gamma0 frameSame readsSame nilTyCtx 0 rowsVal
    | throwError "marginalize: loop rows expression is not residual{indentExpr rowsVal}"
  let initRules ← flattenLinearScript initial
  let turnRules ← flattenLinearScript turn
  let startRes ← directBlock none gamma0 gamma0 true (some (uTerm, uPlacesLoop)) initCode initRules
  let eachGamma := mkConsCtx elemTy (mkConsCtx stateTy gamma0)
  let eachSb := mkSuffixCons gamma0 (mkConsCtx stateTy gamma0) elemTy
    (mkSuffixCons gamma0 gamma0 stateTy (mkSuffixRefl gamma0))
  let eachRb := mkSuffixCons gamma0 loopDelta elemTy
    (mkSuffixCons gamma0 gamma0 rowsTy (mkSuffixRefl gamma0))
  let eachPlace := mkPhraseVar eachDelta rowsTy (mkVarTail loopDelta rowsTy elemTy (mkVarHead gamma0 rowsTy))
  let eachElemRead := mkPhraseVar (mkConsCtx nodesTy eachDelta) elemTy
    (mkVarTail eachDelta elemTy nodesTy (mkVarHead loopDelta elemTy))
  let eachTail := mkReadsSame eachDelta nodesSingletonCtx gamma0 eachRb
  let eachReads := mkReadsCons eachDelta nodesSingletonCtx (mkConsCtx stateTy gamma0) elemTy eachElemRead
    (mkReadsCons eachDelta nodesSingletonCtx gamma0 stateTy uPlacesEach eachTail)
  let eachSt : DirectState := {
    count := keep, gamma0, delta0 := gamma0, gamma := eachGamma, delta := eachDelta,
    sourceBase := eachSb, residualBase := eachRb, place := eachPlace, reads := eachReads,
    prefixEntries := [{ ty := elemTy, val := eachElemRead }, { ty := stateTy, val := uPlacesEach }],
    ending := eachRb
  }
  let eachRes ← directBlock (some eachSt) gamma0 gamma0 true (some (uTerm, uPlacesLoop)) stepCode turnRules
  let loopGrade ← joinGrades startRes.resGrade eachRes.resGrade
  let raisedInit :=
    if (← isProbGrade startRes.resGrade) && !(← isProbGrade eachRes.resGrade) then
      mkApp3 (mkConst ``Code.lift) gamma0 rowsTy startRes.residual
    else startRes.residual
  let raisedStep :=
    if !(← isProbGrade startRes.resGrade) && (← isProbGrade eachRes.resGrade) then
      mkApp3 (mkConst ``Code.lift) eachDelta rowsTy eachRes.residual
    else eachRes.residual
  let loopRes := mkAppN (mkConst ``Code.foldM)
    #[gamma0, elemTy, rowsTy, loopGrade, raisedInit, raisedStep, rowsVal']
  let invAfterGamma := mkConsCtx stateTy gamma0
  let invPlace := mkPhraseVar loopDelta rowsTy (mkVarHead gamma0 rowsTy)
  let invTail := mkReadsSame loopDelta nodesSingletonCtx gamma0
    (mkSuffixCons gamma0 gamma0 rowsTy (mkSuffixRefl gamma0))
  let invReads := mkReadsCons loopDelta nodesSingletonCtx gamma0 stateTy uPlacesLoop invTail
  let invFrame := mkNetFrame loopDelta invAfterGamma keep invPlace invReads
  let basePf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.J.networkLoop)
    #[mkNatLit keep, gamma0, elemTy, stateTy, srcGrade, startRes.resGrade, eachRes.resGrade,
      frameSame, initCode, stepCode, rowsVal, rowsVal', startRes.residual, eachRes.residual,
      uTerm, hRows, startRes.proof, eachRes.proof]
  let pf ← if lifted then mkAppM ``RePPL.Inference.Marginal.Frame.Leaves.J.lift #[basePf] else pure basePf
  return { keep, stateTy, uTerm, uPlacesLoop, loopGrade, loopRes, invFrame, proof := pf }

private meta def packageCollapsed (gamma srcGrade outTy source : Expr) (count : Nat)
    (resGrade residual retVal after derivPf : Expr) : Expr :=
  let rowsGamma := mkConsCtx rowsTy gamma
  let nodesRowsGamma := mkConsCtx nodesTy rowsGamma
  let nodesDraw := mkApp3 (mkConst ``RePPL.Inference.Marginal.Network.Direct.nodesDrawCall)
    rowsGamma (mkNatLit count) (mkPhraseVar rowsGamma rowsTy (mkVarHead gamma rowsTy))
  let readback := mkAppN (mkConst ``Code.bind)
    #[rowsGamma, nodesTy, outTy, probGrade, probGrade, nodesDraw,
      mkApp3 (mkConst ``Code.ret) nodesRowsGamma outTy retVal]
  let plain := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.collapsedNetwork_plain)
    #[gamma, resGrade, outTy, mkNatLit count, residual, retVal]
  mkAppN (mkConst ``Frame.Collapsed.mk)
    #[gamma, srcGrade, outTy, source, resGrade, rowsTy, residual, after, readback,
      rowsTy, residual, after, derivPf, plain]

private meta def directProgram (source : Expr) (script : Script) : MetaM Expr := do
  let sourceTy ← whnfR (← inferType source)
  let gamma := sourceTy.getArg! 0
  let srcJudg ← whnfR (sourceTy.getArg! 1)
  let srcGrade := srcJudg.getArg! 0
  let outTy := srcJudg.getArg! 1
  let exposed ← unfoldProgram source
  let (outerLifted, bodyCode) ← match ← matchLift? exposed with
    | some (_, _, inner) => pure (true, inner)
    | none => pure (false, exposed)
  let wrapOuter (pf : Expr) : MetaM Expr :=
    if outerLifted then mkAppM ``RePPL.Inference.Marginal.Frame.Leaves.J.lift #[pf] else pure pf
  match splitTopLoop? script with
  | some (initial, turn, none) =>
      let lp ← directLoop gamma bodyCode initial turn
      let rowsGamma := mkConsCtx rowsTy gamma
      let unpackVal := mkApp5 (mkConst ``UnpackTerm.unpack)
        (mkNatLit lp.keep) (mkConsCtx nodesTy rowsGamma) (mkVarHead rowsGamma nodesTy) outTy lp.uTerm
      let afterReads := mkReadsCons rowsGamma nodesSingletonCtx gamma outTy unpackVal
        (mkReadsSame rowsGamma nodesSingletonCtx gamma
          (mkSuffixCons gamma gamma rowsTy (mkSuffixRefl gamma)))
      let after := mkNetFrame rowsGamma (mkConsCtx outTy gamma) lp.keep
        (mkPhraseVar rowsGamma rowsTy (mkVarHead gamma rowsTy)) afterReads
      let bodyGrade := if outerLifted then probGrade else srcGrade
      let convPf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.J.networkConvertReadback)
        #[mkNatLit lp.keep, gamma, outTy, bodyGrade, lp.loopGrade,
          mkApp (mkConst ``Frame.same) gamma, bodyCode, lp.loopRes, lp.uTerm, lp.proof]
      let finalPf ← wrapOuter convPf
      return packageCollapsed gamma srcGrade outTy source lp.keep lp.loopGrade lp.loopRes unpackVal after finalPf
  | some (initial, turn, some rest) =>
      let some (_, _, _, _, _, loopCode, restCode) ← matchBind? bodyCode
        | throwError "marginalize: expected bind after loop{indentExpr bodyCode}"
      let lp ← directLoop gamma loopCode initial turn
      let rowsGamma := mkConsCtx rowsTy gamma
      let restSb := mkSuffixCons gamma gamma lp.stateTy (mkSuffixRefl gamma)
      let restRb := mkSuffixCons gamma gamma rowsTy (mkSuffixRefl gamma)
      let restPlace := mkPhraseVar rowsGamma rowsTy (mkVarHead gamma rowsTy)
      let restReads := mkReadsCons rowsGamma nodesSingletonCtx gamma lp.stateTy lp.uPlacesLoop
        (mkReadsSame rowsGamma nodesSingletonCtx gamma restRb)
      let restSt : DirectState := {
        count := lp.keep, gamma0 := gamma, delta0 := gamma,
        gamma := mkConsCtx lp.stateTy gamma, delta := rowsGamma,
        sourceBase := restSb, residualBase := restRb, place := restPlace, reads := restReads,
        prefixEntries := [{ ty := lp.stateTy, val := lp.uPlacesLoop }],
        ending := restRb
      }
      let restRes ← directBlock (some restSt) gamma gamma false none restCode (← flattenLinearScript rest)
      let seqPf ← mkAppM ``J.seq #[lp.proof, restRes.proof]
      let (finalGrade, finalResidual, bodyPf) ←
        if restRes.isTrivialRet then
          let bodyGrade := if outerLifted then probGrade else srcGrade
          let elimPf := mkAppN (mkConst ``RePPL.Inference.Marginal.Network.Direct.J.elimTrailingRet)
            #[gamma, gamma, outTy, rowsTy, bodyGrade, lp.loopGrade,
              mkApp (mkConst ``Frame.same) gamma, bodyCode, lp.loopRes, restRes.after, seqPf]
          pure (lp.loopGrade, lp.loopRes, elimPf)
        else
          let combinedGrade ← joinGrades lp.loopGrade restRes.resGrade
          let combinedRes := mkAppN (mkConst ``Code.bind)
            #[gamma, rowsTy, rowsTy, lp.loopGrade, restRes.resGrade, lp.loopRes, restRes.residual]
          pure (combinedGrade, combinedRes, seqPf)
      let finalPf ← wrapOuter bodyPf
      return packageCollapsed gamma srcGrade outTy source restRes.finalCount finalGrade finalResidual
        restRes.retVal restRes.after finalPf
  | none =>
      let rules ← flattenLinearScript script
      let res ← directBlock none gamma gamma false none bodyCode rules
      let finalPf ← wrapOuter res.proof
      return packageCollapsed gamma srcGrade outTy source res.finalCount res.resGrade res.residual
        res.retVal res.after finalPf

private meta def planNetwork? (jointOnly : Bool) : TacticM (Except MessageData (Option Script)) := do
  let some source ← collapsedSource? (← getMainTarget)
    | return .error "marginalize: not a collapse goal"
  let unfolded ← unfoldProgram source
  let program ← Read.read 0 (fun _ => pure none) unfolded
  let known ← Facts.registered
  match ← PlanView.planProgram known unfolded program { joint := jointOnly, strict := true } with
  | .error refusal => return .error (PlanView.refused refusal)
  | .ok (plan, _) =>
      let script := scriptOf plan
      return .ok (if usesNetwork script then some script else none)

meta def runNetworkScript (script : Script) : TacticM Unit := do
  let goal ← getMainGoal
  let some source ← collapsedSource? (← goal.getType)
    | throwError "marginalize: not a collapse goal"
  let collapsed ← directProgram source script
  goal.assign collapsed
  replaceMainGoal []

/-- Plan and derive a `Collapsed` program using the unified network planner and interpreter. -/
meta def jointCollapse : TacticM Unit := do
  match ← planNetwork? true with
  | .error msg => throwError msg
  | .ok none => throwError "marginalize: no family holds these latents together"
  | .ok (some script) => runNetworkScript script

end Network

open Lean Meta Elab Tactic in
private meta def writeCollapsedAnswerIfDef (source : Expr) (goalType : Expr) : TacticM Unit := do
  unless RePPL.Graphics.reppl.show.write.get (← getOptions) do return
  let some declName ← Term.getDeclName? | return
  if declName.isAnonymous || declName.isInternal || isPrivateName declName then return
  let written := declName.getString!
  if written.isEmpty || written.startsWith "_" then return
  let line := ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line
  let env ← getEnv
  let progWritten := (← ppExpr source).pretty 100
  let mut progFields : List (String × Json) :=
    [("role", Json.str "M"), ("written", Json.str progWritten)]
  let mut valueStr := ""
  if let some (context, view) ← Ch.Surface.Core.viewType (← inferType source) then
    let value? := match view with
      | .code _ ty | .val ty => some ty
      | _ => none
    if let some value := value? then
      let shown ← PrettyPrinter.delab value
      let inner : TSyntax `term :=
        if shown.raw.isOfKind ``RePPL.Ch.Syntax.Type.Glyph.tyTerm then
          ⟨shown.raw.getArg 1⟩
        else shown
      valueStr := (← PrettyPrinter.ppTerm inner).pretty 100
      progFields := progFields ++ [
        ("value", Json.str valueStr),
        ("valueSpans", Json.arr (RePPL.Inference.Core.Reading.annotateChurchSpans env valueStr))]
    let mut entries : Array Expr := #[]
    let mut rest ← whnfR context
    repeat
      match rest.getAppFnArgs with
      | (``List.cons, #[_, entry, tail]) =>
          entries := entries.push entry
          rest ← whnfR tail
      | _ => break
    let names := ((← Ch.Surface.Core.parameterNames? source).getD []).toArray
    let entriesRev := entries.reverse
    let mut parameters : Array Json := #[]
    for idx in [:entriesRev.size] do
      if let some entry := entriesRev[idx]? then
        let name? := if names.size == entriesRev.size then names[idx]? else none
        let shown ← PrettyPrinter.delab entry
        let inner : TSyntax `term :=
          if shown.raw.isOfKind ``RePPL.Ch.Syntax.Type.Glyph.tyTerm then
            ⟨shown.raw.getArg 1⟩
          else shown
        let entryStr := (← PrettyPrinter.ppTerm inner).pretty 100
        let nameJson : Json := match name? with
          | some n => Json.str n.toString
          | none => Json.null
        parameters := parameters.push <| Json.mkObj [
          ("name", nameJson),
          ("type", Json.str entryStr),
          ("typeSpans", Json.arr (RePPL.Inference.Core.Reading.annotateChurchSpans env entryStr))]
    progFields := progFields ++ [("parameters", Json.arr parameters)]
  let (askedText, askedSpans) ←
    RePPL.Inference.Core.Reading.exprSpans goalType #[(source, progWritten)] 100
  let formula := s!"∀ θ, ⟦{written} θ⟧ = ⟦{progWritten} θ⟧"
  let meaningRef := `RePPL.Ch.Meaning.Safe.Meaning.meaning
  let formulaSpans := RePPL.Inference.Core.Reading.compactSpans #[
    RePPL.Inference.Core.Reading.spanText "∀ θ, ",
    RePPL.Inference.Core.Reading.spanRefParts meaningRef
      (#[RePPL.Inference.Core.Reading.spanText "⟦"] ++
        RePPL.Inference.Core.Reading.localAtomSpans written ++
        #[RePPL.Inference.Core.Reading.spanText " θ⟧"]),
    RePPL.Inference.Core.Reading.spanText " = ",
    RePPL.Inference.Core.Reading.spanRefParts meaningRef
      (#[RePPL.Inference.Core.Reading.spanText "⟦"] ++
        RePPL.Inference.Core.Reading.localAtomSpans progWritten ++
        #[RePPL.Inference.Core.Reading.spanText " θ⟧"])]
  let deliveredText := s!"Collapse (of {progWritten})"
  let deliveredSpans := #[
    RePPL.Inference.Core.Reading.spanRef ``RePPL.Inference.Marginal.Frame.Collapse "Collapse",
    RePPL.Inference.Core.Reading.spanText " (of ",
    RePPL.Inference.Core.Reading.spanLocal progWritten progWritten,
    RePPL.Inference.Core.Reading.spanText ")"]
  let view := Json.mkObj [
    ("kind", Json.str "answer"),
    ("answer", Json.str written),
    ("request", Json.str "Collapsed"),
    ("asked", Json.str askedText),
    ("askedSpans", Json.arr askedSpans),
    ("programs", Json.arr #[Json.mkObj progFields]),
    ("noun", Json.str s!"a marginalized form of `{progWritten}`"),
    ("run", Json.str s!"it collapses conjugate latents into a smaller residual program `{written}.residual` followed by a normalized conditional readback `{written}.readback`"),
    ("returns", Json.str s!"a collapsed program with value type `{valueStr}`"),
    ("gloss", Json.str s!"For each choice of its parameters θ, `{progWritten}` denotes a measure on `{valueStr}`, written ⟦`{progWritten}` θ⟧. `{written}` analytically eliminates conjugate latent variables into `{written}.residual`, preserving the exact marginal likelihood, followed by a normalized conditional draw `{written}.readback`. Running `{written}` denotes the exact same measure ⟦`{progWritten}` θ⟧ at every θ, and `{written}.residual` can be passed to `WeightedSampler` or `Mass`."),
    ("explanation", Json.str "Analytically eliminates conjugate latent variables into a residual program preserving the exact marginal likelihood, followed by a normalized conditional readback whose composition denotes the exact law of the source program."),
    ("delivered", Json.str deliveredText),
    ("deliveredSpans", Json.arr deliveredSpans),
    ("formula", Json.str formula),
    ("formulaSpans", Json.arr formulaSpans),
    ("characterization", Json.str (toString ``RePPL.Inference.Marginal.sat_collapseRequest_pointwise)),
    ("statement", Json.str formula),
    ("statementSpans", Json.arr formulaSpans),
    ("assumes", Json.arr #[])]
  let file := s!"{written}.answer"
  IO.FS.writeFile s!"{file}.view.json" <|
    (Json.mkObj [("name", Json.str file), ("line", Json.num line), ("view", view)]).compress ++ "\n"

open Lean Elab Tactic RePPL.Ch.Surface.Sites in
private meta def runPlan (source : Expr) (strict showPlan : Bool) (namedSites : Option (Array RePPL.Ch.Surface.Sites.Site)) :
    TacticM Unit := do
  let (_, written, _) ← Read.sourceForm source
  let unfolded := written.consumeMData
  let program ← Read.read 0 (fun _ => pure none) unfolded
  let known ← Facts.registered
  match ← PlanView.planProgram known unfolded program { strict } namedSites with
  | .error refusal =>
      let extra := match refusal with
        | .needsFact callee =>
            match program.callees[callee.index]? with
            | some c => m!" ({c})"
            | none => m!""
        | _ => m!""
      throwError "marginalize: {PlanView.refused refusal}{extra}"
  | .ok (plan, _) =>
      if showPlan then
        logInfo ("\n".intercalate (PlanView.lines "" plan))
      unless strict do
        let early := (reportedDraws plan).eraseDups
        for cell in early do
          logInfo m!"marginalize: delayed latent {PlanView.site cell} is drawn before its boundary"
      if RePPL.Graphics.reppl.show.write.get (← getOptions) then
        if let some summary ← observing? (PlanView.analyzePlan known written program (.ok plan)) then
          let goal ← getMainGoal
          let proof ← mkFreshExprSyntheticOpaqueMVar (← goal.getType) (← goal.getTag)
          goal.assign (PlanView.record summary proof)
          replaceMainGoal [proof.mvarId!]
      let netScript := Network.scriptOf plan
      if Network.usesNetwork netScript then
        Network.runNetworkScript netScript
      else
        interpretPlanTop known source plan

open Lean Elab Tactic RePPL.Ch.Surface.Sites in
/-- Plan and interpret a collapse. When no delay is requested, a proof for the whole source also suffices. -/
meta def runMarginalize (strict showPlan : Bool) (namedSites : Option (Array RePPL.Ch.Surface.Sites.Site)) :
    TacticM Unit := onOwnAccount do
  let goalType ← getMainTarget
  let some source ← collapsedSource? goalType | throwUnsupportedSyntax
  let plan := runPlan source strict showPlan namedSites
  if !strict && namedSites.any (·.isEmpty) then
    let saved ← saveState
    try plan
    catch error =>
      if error.isRuntime then throw error
      saved.restore
      let proof ← try
          Term.withoutErrToSorry <| withoutRecover <|
            applyNamed ``RePPL.Inference.Marginal.Frame.Collapsed.identity [(`M, source)]
              [(`safe, ← `(tactic| first | assumption | safe))]
        catch inner =>
          if inner.isRuntime then throw inner
          throwError "marginalize []: provide a proof that the program is safe at every input\n{error.toMessageData}"
      (← getMainGoal).assign proof
      replaceMainGoal []
      if showPlan then logInfo "identity"
  else plan
  writeCollapsedAnswerIfDef source goalType

open Lean Elab Tactic RePPL.Ch.Surface.Sites in
/-- Resolve named binders against the goal's declared program and run `runMarginalize`. -/
meta def runMarginalizeNamed (strict showPlan : Bool) (names : Array Ident) : TacticM Unit := do
  let some source ← collapsedSource? (← getMainTarget) | throwUnsupportedSyntax
  let some declaration := source.getAppFn.constName?
    | throwError "marginalize: the program is not a declaration{indentExpr source}"
  let sites ← PlanView.delaySites declaration (← names.mapM fun name => `(chDecision| delay $name:ident))
  runMarginalize strict showPlan (some sites)

declare_syntax_cat plan_rule
syntax ident num* : plan_rule
declare_syntax_cat plan_script
syntax plan_rule+ : plan_script
syntax "↑" plan_script : plan_script
syntax "{" sepBy1(plan_script, "; ") "}" : plan_script
syntax "repeat " plan_script ppSpace plan_script : plan_script
syntax "cases " plan_script ppSpace plan_script : plan_script

open Lean Elab in
/-- A rule written by its name, and numeric positions or counts where it takes them. -/
meta def readRule : TSyntax `plan_rule → MacroM Rule
  | `(plan_rule| $name:ident $args:num*) =>
      let a0 := (args[0]?.map (·.getNat)).getD 0
      let a1 := (args[1]?.map (·.getNat)).getD 0
      match name.getId with
      | `pass => pure .pass
      | `alias => pure .alias
      | `defer => pure .defer
      | `extend => pure .extend
      | `absorb => pure .absorb
      | `absorbStored => pure .absorbStored
      | `draw => pure (.draw a0)
      | `front => pure (.front a0)
      | `store => pure .store
      | `network => pure (.network a0)
      | `grow => pure (.grow a0)
      | `absorbRow => pure (.absorbRow a0)
      | `newest => pure (.newest a0 a1)
      | other => Macro.throwError s!"no rule {other}"
  | _ => Macro.throwUnsupported

open Lean Elab in
/-- A plan written out. -/
meta partial def readScript : TSyntax `plan_script → MacroM Script
  | `(plan_script| $rules:plan_rule*) => return .steps (← rules.toList.mapM readRule)
  | `(plan_script| ↑$body:plan_script) => return .lift (← readScript body)
  | `(plan_script| cases $left:plan_script $right:plan_script) =>
      return .branch (← readScript left) (← readScript right)
  | `(plan_script| repeat $initial:plan_script $turn:plan_script) =>
      return .loop (← readScript initial) (← readScript turn)
  | `(plan_script| { $statements:plan_script;* }) => do
      let statements ← statements.getElems.toList.mapM readScript
      match statements.reverse with
      | [] => Macro.throwUnsupported
      | last :: before => return .block (before.foldl (fun rest first => .seq first rest) last)
  | _ => Macro.throwUnsupported

open Lean Elab Tactic in
/-- Derive a collapse by a plan written out: each statement's rules, a nested
block in braces. The pins' way to run the interpreter on a plan. -/
elab "run_plan " script:plan_script : tactic => withMainContext do
  let script ← liftMacroM (readScript script)
  if Network.usesNetwork script then
    Network.runNetworkScript script
  else
    let goal ← getMainGoal
    let some source ← collapsedSource? (← goal.getType) | throwError "not a collapse"
    let known ← Facts.registered
    interpretScalar source fun place frame => node known place frame source script

end RePPL.Inference.Marginal.Marginalize.Interpret

namespace RePPL.Inference.Marginal.Marginalize

open Lean Elab Tactic
open RePPL.Inference.Marginal.Marginalize.Interpret

/-- Integrate out latent variables and recover their values later by sampling
from a conditional distribution. `marginalize` constructs a residual program
and a probability program for this last step, and proves that their
composition has the law of the original program.

We can use the tactic on a `Collapsed` goal or to rewrite a request before
calling `derive`. Write `marginalize x, z` to defer just those variables,
`marginalize []` to defer none, or `marginalize` to let the planner use the
available conjugacy results. `#frame_facts` lists the theorems it can use. -/
@[api marginalization]
syntax (name := marginalizeTactic) "marginalize" (("[" "]") <|> (colGt ident),+)? : tactic

/-- Use an existing `Collapsed M` answer for the source `M` and compile its
program without planning again. -/
@[api marginalization]
syntax (name := marginalizeUsingTactic) "marginalize " "using " term : tactic

/-- Strict variant of `marginalize` that refuses with an error whenever any
deferred latent would have to be drawn before its scope boundary (the final
return of the program or loop turn) or whenever a named latent matches no
registered conjugate family. -/
@[api marginalization]
syntax (name := marginalizeStrictTactic) "marginalize!" ((colGt ident),+)? : tactic

/-- Diagnostic variant of `marginalize` that prints the `Plan` executed before
deriving the collapsed program. -/
@[api marginalization]
syntax (name := marginalizeQueryTactic) "marginalize?" (("[" "]") <|> (colGt ident),+)? : tactic

/-- Strict diagnostic variant of `marginalize!` that prints the `Plan` executed
before deriving the collapsed program. -/
@[api marginalization]
syntax (name := marginalizeStrictQueryTactic) "marginalize!?" ((colGt ident),+)? : tactic

/-- Run a `marginalize` step on a `Collapsed` goal. -/
@[tactic marginalizeTactic, tactic marginalizeUsingTactic, tactic marginalizeStrictTactic,
  tactic marginalizeQueryTactic, tactic marginalizeStrictQueryTactic]
meta def collapseBy : Tactic
  | `(tactic| marginalize) => runMarginalize false false none
  | `(tactic| marginalize [ ]) => runMarginalize false false (some #[])
  | `(tactic| marginalize using $answer:term) => do
    unless (← collapsedSource? (← getMainTarget)).isSome do throwUnsupportedSyntax
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| exact $answer))
  | `(tactic| marginalize $names:ident,*) => runMarginalizeNamed false false names.getElems
  | `(tactic| marginalize!) => runMarginalize true false none
  | `(tactic| marginalize! $names:ident,*) => runMarginalizeNamed true false names.getElems
  | `(tactic| marginalize?) => runMarginalize false true none
  | `(tactic| marginalize? [ ]) => runMarginalize false true (some #[])
  | `(tactic| marginalize? $names:ident,*) => runMarginalizeNamed false true names.getElems
  | `(tactic| marginalize!?) => runMarginalize true true none
  | `(tactic| marginalize!? $names:ident,*) => runMarginalizeNamed true true names.getElems
  | _ => throwUnsupportedSyntax

end RePPL.Inference.Marginal.Marginalize

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
