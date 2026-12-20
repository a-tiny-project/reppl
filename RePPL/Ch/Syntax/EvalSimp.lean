module
import Lean.Meta.Tactic.Simp.RegisterCommand

public meta import Lean.Elab.Command
meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Meta.Tactic.Simp.Simproc
meta import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.ReservedNameAction
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.ReservedNameAction
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The simp set of the pure evaluator's arm equations.

`Phrase.eval` is exposed and irreducible: the kernel may compute it, as
`decide +kernel` does, while the elaborator does not unfold it. The set
`phrase_eval` holds exactly its arm equations, one per arm in the order of the
arms, which `arm_equations (simp := phrase_eval) Phrase.eval` adds, and every
module rewrites `Phrase.eval` with `simp only [phrase_eval]`.

Every module outside `RePPL.Ch.Syntax.Core` is held to the set. The linter
`evaluatorGate`, which runs at each command and takes no option, refuses a
`simp` or `rw` rule naming `Phrase.eval`, a use of its equations
`Phrase.eval.eq_def`, `eq_unfold` and `eq_<n>`, and an `import all` of
`RePPL.Ch.Syntax.Core` anywhere in the module's imports. Elaborators refuse
`unfold` and `delta` of `Phrase.eval` before Lean tries to state its equations,
and a `with_unfolding_all` block in which the elaborator unfolds the evaluator
or which sets `diagnostics` inside it.
The kernel may still compute the evaluator under any of them. A meta-program that reads the body at
`withTransparency .all` leaves no such trace, and the gate does not see it. -/

namespace RePPL.Ch.Syntax.EvalSimp

/-- The arm equations of `Phrase.eval`. -/
register_simp_attr phrase_eval

-- `register_simp_attr` registers the attribute, and its simproc attribute
-- `phrase_eval_proc`, at the meta phase, so the guard runs there too.
-- `arm_equations` adds to the sets' extensions directly, so the two attributes
-- written in source are the only other ways in, and both are refused.
meta initialize
  for attributeName in [`phrase_eval, `phrase_eval_proc] do
    let some implementation := (← Lean.attributeMapRef.get)[attributeName]?
      | throw (IO.userError s!"no attribute `{attributeName}` is registered")
    Lean.attributeMapRef.modify (·.insert attributeName { implementation with
      add := fun declaration _ _ =>
        throwError "`{attributeName}` holds exactly `Phrase.eval`'s arm equations and \
          simproc, which `arm_equations` adds: state `{declaration}` as a lemma and \
          name it instead" })

section Gate

open Lean Elab Command Meta

/-- The evaluator the gate holds to its arm equations. -/
meta def sealedEvaluator : Name := `RePPL.Ch.Syntax.Core.Phrase.eval

/-- The module that owns the evaluator's body. -/
meta def evaluatorOwner : Name := `RePPL.Ch.Syntax.Core

/-- An equation of the evaluator's body: `eq_def`, `eq_unfold` or `eq_<n>`. -/
meta def bodyEquation : Name → Bool
  | .str parent last =>
      parent == sealedEvaluator &&
        (last == "eq_def" ||
          last == "eq_unfold" ||
          (last.startsWith "eq_" && last.length > 3 && (last.drop 3).all Char.isDigit))
  | _ => false

/-- The rules `stx` names: each `simp` and `rw` rule's term and each `unfold`
and `delta` argument. -/
meta partial def namedRules (stx : Syntax) : Array Syntax :=
  let own : Array Syntax :=
    if stx.isOfKind ``Parser.Tactic.simpLemma || stx.isOfKind ``Parser.Tactic.rwRule then
      #[stx.getArgs.back!]
    else if stx.isOfKind ``Parser.Tactic.unfold ||
        stx.isOfKind ``Parser.Tactic.delta ||
        stx.isOfKind ``Parser.Tactic.Conv.unfold ||
        stx.isOfKind ``Parser.Tactic.Conv.delta then
      stx[1].getArgs
    else #[]
  stx.getArgs.foldl (fun found child => found ++ namedRules child) own

/-- Whether `stx` and `rule` cover the same source. -/
meta def sameRange (stx rule : Syntax) : Bool :=
  match stx.getRange?, rule.getRange? with
  | some left, some right => left.start == right.start && left.stop == right.stop
  | _, _ => false

/-- The module of `env`'s imports that imports `evaluatorOwner` all, if one
does: the module itself or one it reaches. -/
meta def evaluatorUnsealer? (env : Environment) : Option Name :=
  let unseals (imports : Array Import) := imports.any fun imported =>
    imported.importAll && imported.module == evaluatorOwner
  if unseals env.imports then some env.mainModule
  else
    (List.range env.header.moduleData.size).findSome? fun index =>
      if unseals env.header.moduleData[index]!.imports then some env.header.modules[index]!.module
      else none

/-- The modules the gate has checked for an `import all` of `evaluatorOwner`. -/
meta initialize checkedModules : IO.Ref NameSet ← IO.mkRef {}

/-- The places in `tree` that read the evaluator's body, each with the name it
reads by: a term naming `Phrase.eval` that is a `simp`, `rw`, `unfold` or
`delta` rule of `tactic`, the innermost tactic around it, and a term naming
one of the body's equations. A rule is elaborated inside the tactic that names
it, and a macro's rule inside the tactic the macro writes, so the innermost
tactic's rules are the only rules the term can be. -/
meta partial def bodyReads (tactic : Syntax) (found : Array (Syntax × Name)) :
    InfoTree → Array (Syntax × Name)
  | .context _ tree => bodyReads tactic found tree
  | .hole _ => found
  | .node info children =>
      let tactic := match info with
        | .ofTacticInfo inner => inner.stx
        | _ => tactic
      let found := match info with
        | .ofTermInfo term =>
            match term.expr.constName? with
            | some name =>
                -- A name elaborates to several terms at one place, as `rw` adds each
                -- equation it rewrites by, so each place is reported once.
                if !(name == sealedEvaluator || bodyEquation name) ||
                    found.any (sameRange term.stx ·.1) then
                  found
                else if name == sealedEvaluator &&
                    !(namedRules tactic).any (sameRange term.stx) then
                  found
                else found.push (term.stx, name)
            | none => found
        | _ => found
      children.foldl (bodyReads tactic) found

/-- Hold a command outside `RePPL.Ch.Syntax.Core` to `Phrase.eval`'s arm
equations. -/
meta def evaluatorGate : Linter where
  run command := do
    let env ← getEnv
    if env.mainModule == evaluatorOwner || !env.contains sealedEvaluator then return
    unless (← checkedModules.get).contains env.mainModule do
      checkedModules.modify (·.insert env.mainModule)
      if let some unsealer := evaluatorUnsealer? env then
        logErrorAt command m!"`{unsealer}` imports `{evaluatorOwner}` all, which exposes \
          `{sealedEvaluator}`'s body to its importers: import it without `all` and rewrite \
          with `simp only [phrase_eval]`"
    for tree in ← getInfoTrees do
      for (place, name) in bodyReads .missing #[] tree do
        if name == sealedEvaluator then
          logErrorAt place m!"unfolding `{sealedEvaluator}` by name reads its body, which \
            only `{evaluatorOwner}` reads: rewrite with `simp only [phrase_eval]`, its arm \
            equations"
        else
          logErrorAt place m!"`{name}` states `{sealedEvaluator}`'s body, which only \
            `{evaluatorOwner}` reads: rewrite with `simp only [phrase_eval]`, its arm equations"

meta initialize addLinter evaluatorGate

/-- Refuse `unfold` or `delta` of `Phrase.eval` before Lean tries to state its
equations, which outside the owner fails only after seconds. The refusal is
logged and leaves the goal as it was: Lean runs its own tactic after an
elaborator that throws. Any other target goes to Lean's own tactic. -/
meta def refuseEvaluatorTargets (targets : Array Syntax) : Tactic.TacticM Unit := do
  if (← getEnv).mainModule == evaluatorOwner then throwUnsupportedSyntax
  let mut refused := false
  for target in targets do
    let name? ← try some <$> resolveGlobalConstNoOverload target catch _ => pure none
    if name? == some sealedEvaluator then
      refused := true
      logErrorAt target m!"unfolding `{sealedEvaluator}` by name reads its body, which only \
        `{evaluatorOwner}` reads: rewrite with `simp only [phrase_eval]`, its arm equations"
  unless refused do throwUnsupportedSyntax

/-- How many times the elaborator has unfolded `Phrase.eval`, as counted while
diagnostics are on. -/
meta def evaluatorUnfoldings : MetaM Nat :=
  return ((← getThe Meta.State).diag.unfoldCounter.find? sealedEvaluator).getD 0

/-- A `set_option diagnostics` written inside `stx`, which would switch the
unfold count off for its scope. -/
meta partial def diagnosticsOption? (stx : Syntax) : Option Syntax :=
  if (stx.isOfKind ``Parser.Term.set_option || stx.isOfKind ``Parser.Tactic.set_option) &&
      stx[1].getId == `diagnostics then
    some stx
  else stx.getArgs.findSome? diagnosticsOption?

/-- Run a `with_unfolding_all` block as Lean does, counting the elaborator's
unfoldings of `Phrase.eval`, and refuse it if it unfolded the evaluator. The
count is the one `set_option diagnostics true` reports, switched on for the
block alone; it leaves the caches as they were, which folding the evaluator
by a custom unfolding predicate would not. The kernel may still compute the
evaluator. A `set_option diagnostics` inside the block would switch the count
off for its scope, so it is refused. -/
@[tactic Lean.Parser.Tactic.withUnfoldingAll]
meta def watchEvaluatorUnfoldingAll : Tactic.Tactic := fun stx => do
  if (← getEnv).mainModule == evaluatorOwner || !(← getEnv).contains sealedEvaluator then
    throwUnsupportedSyntax
  if let some option := diagnosticsOption? stx[1] then
    logErrorAt option m!"`set_option diagnostics` inside a `with_unfolding_all` block \
      switches off the count of `{sealedEvaluator}`'s unfoldings for its scope: set it \
      outside the block"
  withTheReader Core.Context (fun context => { context with diag := true }) do
    let before ← evaluatorUnfoldings
    withTransparency .all <| Tactic.evalTactic stx[1]
    if (← evaluatorUnfoldings) > before then
      logErrorAt stx m!"this `with_unfolding_all` unfolds `{sealedEvaluator}`, which only \
        `{evaluatorOwner}` does: rewrite with `simp only [phrase_eval]`, its arm equations"

@[tactic Lean.Parser.Tactic.unfold] meta def refuseEvaluatorUnfold : Tactic.Tactic :=
  fun stx => refuseEvaluatorTargets stx[1].getArgs

@[tactic Lean.Parser.Tactic.delta] meta def refuseEvaluatorDelta : Tactic.Tactic :=
  fun stx => refuseEvaluatorTargets stx[1].getArgs

@[tactic Lean.Parser.Tactic.Conv.unfold] meta def refuseEvaluatorConvUnfold : Tactic.Tactic :=
  fun stx => refuseEvaluatorTargets stx[1].getArgs

@[tactic Lean.Parser.Tactic.Conv.delta] meta def refuseEvaluatorConvDelta : Tactic.Tactic :=
  fun stx => refuseEvaluatorTargets stx[1].getArgs

end Gate

end RePPL.Ch.Syntax.EvalSimp

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
