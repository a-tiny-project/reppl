import Lean
import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Likelihood.Threshold
import RePPL.Ch.Surface
import Trust.Claim

/-! Reading a conditioning's mass from its likelihood.

`closeNormalizable` asks this module, after every hypothesis and registered
lemma has failed, whether the program is a conditioning `condition prior w`
whose likelihood it can bound and show positive. The program is read in one
of two spellings: `Code.condition prior w` as written, or a named program
whose definition, unfolded once, is that conditioning or its
bind-score-return expansion (`unfoldNamedOnce?`).

The likelihood is read by its shape at reducible transparency. A constant is
its own bound and is positive where it is nonzero. A positive value read as a
weight, `positiveToNNReal v`, is positive by its type, and is bounded by a
`CeilingFact` registered at `v`'s head (`callCeiling?`) or by its range. The
clamp `toNNReal (nnrealToReal w)` passes both facts through. Any other
likelihood is bounded by its range and has no positivity rule.

At a call `f.subst call`, a registered `CeilingFact f c` bounds the weight
only where `c` reads no draw. `c` must unfold once to a peak called at
callee parameters, `peak.subst inner`, and each argument the peak reads must
be a value of the caller's scope weakened beneath the draw. `lowerValue?`
reads that value off the argument's syntax, and the proof that the argument is
its weakening rewrites by the equations of `subst`, `rename` and the call's
substitution, one site at a time. A miss names its reason in one line.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Lean Meta Elab Tactic
open Ch Ch.Semantics

variable {context : Ctx} {ty : Ty}

/-! ### Laws of call substitutions -/

/-- A call reads its arguments at the peak's parameters where each argument
does: the newest parameter, then the rest. -/
@[trust_claim] theorem reads_cons {Δg Δ : Ctx} {bound : Ty} {inner : Ch.Substitution Δg Δ}
    {outer : Ch.Substitution Δg context} {parameter : Val Δ bound} {value : Val context bound}
    (call : Ch.Substitution Δ (ty :: context))
    (head : parameter.subst call = value.weaken ty)
    (tail : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty) :
    ∀ {τ : Ty} (boundVar : Var (bound :: Δg) τ),
      ((Ch.Substitution.comp (Ch.Substitution.lift inner) (Ch.Substitution.single parameter))
          boundVar).subst call =
        ((Ch.Substitution.comp (Ch.Substitution.lift outer) (Ch.Substitution.single value))
          boundVar).weaken ty
  | _, .head => head
  | _, .tail boundVar =>
      (congrArg (fun entry => Phrase.subst entry call)
        (Ch.Substitution.call_tail inner parameter boundVar)).trans
        ((tail boundVar).trans (congrArg (fun entry => Phrase.weaken ty entry)
          (Ch.Substitution.call_tail outer value boundVar)).symm)

/-- A peak with no parameters reads nothing. -/
@[trust_claim] theorem reads_nil {Δ : Ctx} (inner : Ch.Substitution [] Δ) (outer : Ch.Substitution [] context)
    (call : Ch.Substitution Δ (ty :: context)) :
    ∀ {τ : Ty} (boundVar : Var [] τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty :=
  fun boundVar => nomatch boundVar

/-- Every entry of a call's substitution is pure where each argument is. -/
@[trust_claim] theorem pure_cons {Δ Γ : Ctx} {bound : Ty} {rest : Ch.Substitution Δ Γ} {argument : Val Γ bound}
    (restPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (rest boundVar))
    (argumentPure : Pure argument) :
    ∀ {τ : Ty} (boundVar : Var (bound :: Δ) τ),
      Pure ((Ch.Substitution.comp (Ch.Substitution.lift rest)
        (Ch.Substitution.single argument)) boundVar)
  | _, .head => argumentPure
  | _, .tail boundVar =>
      (congrArg Ch.Phrase.admitted (Ch.Substitution.call_tail rest argument boundVar)).trans
        (restPure boundVar)

/-- A substitution out of the empty context has no entry to check. -/
@[trust_claim] theorem pure_nil {Γ : Ctx} (rest : Ch.Substitution [] Γ) :
    ∀ {τ : Ty} (boundVar : Var [] τ), Pure (rest boundVar) :=
  fun boundVar => nomatch boundVar

namespace Reading

/-! ### The named program, unfolded once -/

/-- The one deeper match the conditioning rule takes. A named
program, a constant that `namedProgram` accepts and that is not one of
`Ch.Code`'s own definitions, is unfolded exactly once, by its definition's
equation, with the equation as the proof. Nothing is reduced: the body is
the definition's right side as written, and the caller matches it at
reducible transparency only. A registered rewrite can replace this step. -/
def unfoldNamedOnce? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  unless ← namedProgram program do
    return none
  let .const name levels := program | return none
  if (``Ch.Code).isPrefixOf name then
    return none
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | return none
  let proof := mkConst equation levels
  let some (_, _, body) := (← inferType proof).eq? | return none
  return some (body, proof)

/-- The program as `Code.condition prior likelihood`, with the equation that
says so: the program itself, or its one unfolding (`unfoldNamedOnce?`), read
at reducible transparency as the conditioning's expansion. -/
def conditionSite? (program : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  if let (``Ch.Code.condition, #[_, _, prior, likelihood]) := program.getAppFnArgs then
    return some (prior, likelihood, ← mkEqRefl program)
  let some (body, unfolds) ← unfoldNamedOnce? program | return none
  let (``Ch.Phrase.bind, #[_, _, _, _, _, prior, continuation]) :=
      (← whnfR body).getAppFnArgs
    | return none
  let (``Ch.Phrase.bind, #[_, _, _, _, _, scored, _]) := (← whnfR continuation).getAppFnArgs
    | return none
  let (``Ch.Phrase.score, #[_, likelihood]) := (← whnfR scored).getAppFnArgs | return none
  let expands ← try mkAppM ``Ch.Code.condition_expands #[prior, likelihood] catch _ => return none
  let some (_, _, expansion) := (← inferType expands).eq? | return none
  unless ← withReducible (isDefEq body expansion) do
    return none
  return some (prior, likelihood, ← mkEqTrans unfolds (← mkEqSymm expands))

/-! ### Reading a value at the caller's scope -/

/-- The variable below the draw that a variable of the draw's scope names, or
none at the draw itself. -/
def lowerVar? (boundVar : Expr) : MetaM (Option Expr) := do
  match (← whnfR boundVar).getAppFnArgs with
  | (``Ch.Var.tail, #[_, _, _, below]) => return some below
  | _ => return none

/-- Whether a value is built from constructors alone, with no call: its
purity is then computed on the value itself, in time bounded by its size. -/
partial def callFree (value : Expr) (fuel : Nat := 64) : MetaM Bool := do
  if fuel == 0 then
    return false
  let value ← whnfR value
  let .const name _ := value.getAppFn | return false
  unless (``Ch.Phrase).isPrefixOf name && (← getConstInfo name).isCtor do
    return false
  for argument in value.getAppArgs do
    if let (``Ch.Phrase, _) := (← whnfR (← inferType argument)).getAppFnArgs then
      unless ← callFree argument (fuel - 1) do
        return false
  return true

/-- A value of the draw's scope `ty :: context` read as one of `context`, when
it reads no draw: its variables below the draw are renamed down, and the
draw refuses. Only constructors are read, by their own arguments: a call or a
binder refuses, so the value's weakening is its argument by the equations of
`rename` alone, one per node. -/
partial def lowerValue? (outer value : Expr) (fuel : Nat := 64) : MetaM (Option Expr) := do
  if fuel == 0 then
    return none
  let value ← whnfR value
  let .const name levels := value.getAppFn | return none
  unless (``Ch.Phrase).isPrefixOf name && (← getConstInfo name).isCtor do
    return none
  let arguments := value.getAppArgs
  if name == ``Ch.Phrase.var then
    let #[_, ty, boundVar] := arguments | return none
    let some below ← lowerVar? boundVar | return none
    return some (mkAppN (.const name levels) #[outer, ty, below])
  let some scope := arguments[0]? | return none
  let mut lowered := #[outer]
  for argument in arguments[1:] do
    if let (``Ch.Phrase, #[childScope, _]) := (← whnfR (← inferType argument)).getAppFnArgs then
      unless ← isDefEq childScope scope do
        return none
      let some below ← lowerValue? outer argument (fuel - 1) | return none
      lowered := lowered.push below
    else
      lowered := lowered.push argument
  let result := mkAppN (.const name levels) lowered
  try
    Meta.check result
    return some result
  catch _ => return none

/-! ### The ceiling at a call -/

/-- A registered ceiling read at one call: the proofs `LikelihoodBounded.ofCallCeiling`
and `ChurchBound.ofCeiling` take, and the bound `peak.subst outer` at the
caller's scope. -/
structure CallCeiling where
  fact : Expr
  unfolds : Expr
  call : Expr
  callPure : Expr
  outer : Expr
  reads : Expr
  valuePure : Expr
  bound : Expr

/-- The entries of a context written as a literal list, newest first. -/
partial def contextEntries? (context : Expr) (fuel : Nat := 64) : MetaM (Option (List Expr)) := do
  if fuel == 0 then
    return none
  match (← whnfR context).getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, entry, rest]) =>
      return (← contextEntries? rest (fuel - 1)).map (entry :: ·)
  | _ => return none

/-- The layers of a call's substitution as `callSubstitution` builds it,
oldest first: each layer's substitution below it and its argument, above the
substitution out of the empty context at the bottom. -/
partial def callLayers? (substitution : Expr) (fuel : Nat := 64) :
    Option (Expr × Array (Expr × Expr)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match substitution.consumeMData.getAppFnArgs with
    | (``Ch.Substitution.comp, #[_, _, _, lifted, replacement]) =>
      match lifted.consumeMData.getAppFnArgs, replacement.consumeMData.getAppFnArgs with
      | (``Ch.Substitution.lift, #[_, _, _, rest]), (``Ch.Substitution.single, #[_, _, value]) =>
        (callLayers? rest fuel).map fun (bottom, layers) => (bottom, layers.push (rest, value))
      | _, _ => none
    | _ => some (substitution, #[])

/-- The position of a variable from the newest binder. -/
partial def varIndex? (boundVar : Expr) (fuel : Nat := 64) : MetaM (Option Nat) := do
  if fuel == 0 then
    return none
  match (← whnfR boundVar).getAppFnArgs with
  | (``Ch.Var.head, _) => return some 0
  | (``Ch.Var.tail, #[_, _, _, below]) => return (← varIndex? below (fuel - 1)).map (· + 1)
  | _ => return none

/-- One argument's purity, computed on the argument alone. The argument has
no call (`callFree`), so the computation is bounded by its size. -/
def argumentPure? (argument : Expr) : MetaM (Option Expr) := do
  unless ← callFree argument do
    return none
  let proof ← mkFreshExprMVar (← mkAppM ``Ch.Pure #[argument])
  try
    let goals ← proof.mvarId!.apply (← mkConstWithFreshMVarLevels ``rfl)
    unless goals.isEmpty do return none
    return some (← instantiateMVars proof)
  catch _ => return none

/-- Prove one argument read at the caller's scope, `parameter.subst call =
value.weaken ty`, by the equations of `subst`, of the call's substitution and
of `rename`. -/
def readsAt? (goalType : Expr) : TacticM (Option Expr) := do
  let proof ← mkFreshExprMVar goalType
  let saved ← getGoals
  try
    setGoals [proof.mvarId!]
    evalTactic (← `(tactic| simp only [RePPL.Ch.Phrase.subst, RePPL.Ch.Substitution.call_head,
      RePPL.Ch.Substitution.call_tail, RePPL.Ch.Phrase.weaken, RePPL.Ch.Phrase.rename,
      RePPL.Ch.Renaming.weaken]))
    let left ← getGoals
    setGoals saved
    unless left.isEmpty do return none
    -- `simp` states what it proved in its normal form; the caller reads the
    -- equation as asked.
    return some (← mkExpectedTypeHint (← instantiateMVars proof) goalType)
  catch _ =>
    setGoals saved
    return none

/-- The registered ceiling at a call `value` of a named Church function, read
at the caller's scope, or the one line that says why not. -/
def callCeiling? (value : Expr) : TacticM (Except MessageData CallCeiling) := do
  let value := (← instantiateMVars value).consumeMData
  let (``Ch.Phrase.subst, #[_, _, function, _, call]) := value.getAppFnArgs
    | return .error m!"finds no bound on the likelihood, which is not a call of a named \
        Church function"
  let some head ← termHead? function.consumeMData
    | return .error m!"finds no bound on the likelihood, whose function has no name"
  let name := MessageData.ofConstName head
  let some entry := (summariesFor (← getEnv) .ceiling head)[0]?
    | return .error m!"finds no bound on the likelihood: no `@[church]` ceiling is registered \
        for `{name}`"
  let fact ← mkConstWithFreshMVarLevels entry.declName
  let (``CeilingFact, #[_, _, ceiling]) := (← whnfR (← inferType fact)).getAppFnArgs
    | return .error m!"`{MessageData.ofConstName entry.declName}` is not a ceiling"
  let some (ceilingBody, unfolds) ← unfoldNamedOnce? ceiling
    | return .error m!"the ceiling of `{name}` is not a named program"
  let (``Ch.Phrase.subst, #[_, _, peak, _, inner]) := ceilingBody.consumeMData.getAppFnArgs
    | return .error m!"the ceiling of `{name}` is not a call of a peak"
  let some (innerBottom, innerLayers) := callLayers? inner
    | return .error m!"the ceiling of `{name}` calls its peak through a substitution that is \
        not a call's"
  let some (callBottom, callLayers) := callLayers? call
    | return .error m!"the call of `{name}` is not read as its arguments"
  let (``Ch.Phrase, #[scope, _]) := (← whnfR (← inferType value)).getAppFnArgs
    | return .error m!"finds no scope for the likelihood"
  let (``List.cons, #[_, drawType, outerScope]) := (← whnfR scope).getAppFnArgs
    | return .error m!"the likelihood of `{name}` is not read beneath a draw"
  -- Each argument the peak reads, read at the caller's scope.
  let mut outer ← mkAppOptM ``Ch.Surface.closedSubstitution #[some outerScope]
  let mut reads ← mkAppM ``reads_nil #[innerBottom, outer, call]
  for (_, parameter) in innerLayers do
    let (``Ch.Phrase.var, #[_, bound, boundVar]) := (← whnfR parameter).getAppFnArgs
      | return .error m!"the ceiling of `{name}` calls its peak at an entry that is not a \
          parameter of `{name}`"
    let some index ← varIndex? boundVar
      | return .error m!"the ceiling of `{name}` reads a parameter it does not name"
    let some (_, argument) := callLayers[callLayers.size - 1 - index]?
      | return .error m!"the call of `{name}` has no argument at its parameter {index}"
    let some below ← lowerValue? outerScope argument
      | return .error m!"the ceiling of `{name}` reads its argument {index}, which reads the \
          draw, so no bound holds at every draw"
    let some proof ← readsAt? (← mkEq (← mkAppM ``Ch.Phrase.subst #[parameter, call])
        (← mkAppM ``Ch.Phrase.weaken #[drawType, below]))
      | return .error m!"argument {index} of `{name}` is not read as its weakening"
    reads ← mkAppM ``reads_cons #[call, proof, reads]
    outer ← mkAppM ``Ch.Substitution.comp
      #[← mkAppOptM ``Ch.Substitution.lift #[none, none, some bound, some outer],
        ← mkAppM ``Ch.Substitution.single #[below]]
  -- Every argument of the call is pure, computed on the argument.
  let mut callPure ← mkAppM ``pure_nil #[callBottom]
  for h : position in [0:callLayers.size] do
    let (_, argument) := callLayers[position]
    let some argumentPure ← argumentPure? argument
      | return .error m!"argument {callLayers.size - 1 - position} of `{name}` is a call, and \
          the rule reads arguments built from variables, literals and Church operations"
    callPure ← mkAppM ``pure_cons #[callPure, argumentPure]
  let valuePure ← mkAppM ``subst_pure
    #[← mkAppM ``CeilingFact.value_pure #[fact], call, callPure]
  let bound ← mkAppM ``Ch.Phrase.subst #[peak, outer]
  return .ok { fact, unfolds, call, callPure, outer, reads, valuePure, bound }

/-! ### The conditioning rule -/

/-- A likelihood's purity, bound and positivity, as proofs. -/
structure LikelihoodFacts where
  pure : Expr
  bounded : Expr
  positive : Expr

/-- The positivity line, for a likelihood no rule shows positive. -/
def noPositivity : MessageData :=
  m!"finds no positivity for the likelihood: a `toNNReal` of a positive \
    value, or a nonzero constant, is positive"

/-- Read a likelihood's facts from its shape at reducible transparency, or the
one line naming the fact that is missing. -/
partial def likelihoodFacts (likelihood : Expr) (fuel : Nat := 4) :
    TacticM (Except MessageData LikelihoodFacts) := do
  if fuel == 0 then
    return .error noPositivity
  let reduced ← whnfR likelihood
  match reduced.getAppFnArgs with
  | (``Ch.Phrase.nnrat, #[scope, weight]) =>
      let (``List.cons, #[_, drawType, outerScope]) := (← whnfR scope).getAppFnArgs
        | return .error noPositivity
      let purity ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
        (← mkAppM ``Ch.Pure #[reduced])
      let bounded ← mkAppOptM ``LikelihoodBounded.nnrat
        #[some outerScope, some drawType, some weight]
      let nonzero ← mkFreshExprMVar (← mkAppM ``Ne #[weight, ← mkAppOptM ``OfNat.ofNat
        #[some (← inferType weight), some (mkRawNatLit 0), none]])
      let saved ← getGoals
      let closed ← try
          setGoals [nonzero.mvarId!]
          evalTactic (← `(tactic| first | decide | assumption))
          pure (← getGoals).isEmpty
        catch _ => pure false
      setGoals saved
      unless closed do
        return .error m!"leaves {← inferType nonzero}"
      let positive ← mkAppOptM ``LikelihoodPositive.nnrat
        #[some outerScope, some drawType, some weight, some (← instantiateMVars nonzero)]
      return .ok { pure := purity, bounded, positive }
  | (``Ch.Phrase.unary, #[_, _, _, op, operand]) =>
      let op ← whnfR op
      if op.isConstOf ``Ch.UnaryOp.positiveToNNReal then
        match ← callCeiling? operand with
        | .ok ceiling =>
            let bounded ← mkAppM ``LikelihoodBounded.ofCallCeiling
              #[ceiling.fact, ceiling.unfolds, ceiling.call, ceiling.callPure, ceiling.outer,
                ceiling.reads, ceiling.valuePure]
            let positive ← mkAppM ``LikelihoodPositive.positiveToNNReal #[ceiling.valuePure]
            return .ok { pure := ceiling.valuePure, bounded, positive }
        | .error line =>
            -- A call-free value with a range is bounded by its range.
            unless ← callFree operand do
              return .error line
            let some purity ← argumentPure? operand | return .error line
            let some range ← readRange? reduced | return .error line
            let known ← mkFreshExprMVar (← mkEq
              (← mkAppM ``rangeOf #[reduced, ← mkAppM ``Box.unknown
                #[(← valueContext? reduced).getD (mkConst ``List.nil [Level.zero])]])
              (← mkAppM ``Option.some #[range.toExpr]))
            let closed ← try
                let saved ← getGoals
                setGoals [known.mvarId!]
                evalTactic (← `(tactic| decide +kernel))
                let done := (← getGoals).isEmpty
                setGoals saved
                pure done
              catch _ => pure false
            unless closed do
              return .error line
            let bounded ← mkAppM ``LikelihoodBounded.ofRange
              #[purity, ← instantiateMVars known]
            let positive ← mkAppM ``LikelihoodPositive.positiveToNNReal #[purity]
            return .ok { pure := purity, bounded, positive }
      if op.isConstOf ``Ch.UnaryOp.toNNReal then
        if let (``Ch.Phrase.unary, #[_, _, _, inner, nonnegative]) :=
            (← whnfR operand).getAppFnArgs then
          if (← whnfR inner).isConstOf ``Ch.UnaryOp.nnrealToReal then
            match ← likelihoodFacts nonnegative (fuel - 1) with
            | .ok facts =>
                return .ok {
                  pure := facts.pure
                  bounded := ← mkAppM ``LikelihoodBounded.clamped #[facts.bounded]
                  positive := ← mkAppM ``LikelihoodPositive.clamped #[facts.positive] }
            | .error line => return .error line
      return .error noPositivity
  | _ => return .error noPositivity

/-- What the conditioning rule did at one normalizability obligation. -/
inductive ConditionOutcome where
  | closed
  /-- The program is a conditioning the rule cannot close, for the reason
  the line gives. -/
  | refused (line : MessageData)
  /-- The program is not a conditioning the rule reads. -/
  | absent

/-- Close `IsNormalizable (⟦i⟧ input)` for a conditioning from its
likelihood's bound and positivity, through `condition_normalizable_of_eq`. -/
def closeCondition (goal : MVarId) (program : Expr) : TacticM ConditionOutcome :=
  goal.withContext do
    let some (_, likelihood, same) ← conditionSite? program | return .absent
    let rule := MessageData.ofConstName ``condition_normalizable_of_eq
    match ← likelihoodFacts likelihood with
    | .error line => return .refused m!"`{rule}` {line}"
    | .ok facts =>
      let saved ← saveState
      try
        -- The interpretation and the input are read from the goal by `apply`.
        let closing ← mkConstWithFreshMVarLevels ``condition_normalizable_of_eq
        let (arguments, _, _) ← forallMetaTelescopeReducing (← inferType closing)
        for (index, proof) in [(7, same), (9, facts.pure), (10, facts.bounded),
            (11, facts.positive)] do
          unless ← isDefEq arguments[index]! proof do
            saved.restore
            return .refused m!"`{rule}` does not take the likelihood's facts"
        -- An interpretation the goal leaves open is the caller's to fill, as
        -- `deriveMassEvidence` fills its reference.
        let own ← getMVars (← instantiateMVars (← goal.getType))
        let goals ← goal.apply (mkAppN closing arguments)
        let own ← own.filterMapM fun pending => do
          let filled ← instantiateMVars (.mvar pending)
          pure (if filled.isMVar then some filled.mvarId! else none)
        let goals := goals.filter (!own.contains ·)
        if goals.isEmpty then
          return .closed
        saved.restore
        return .refused m!"`{rule}` leaves \
          {MessageData.joinSep (← goals.mapM fun side => do
            pure (MessageData.ofExpr (← instantiateMVars (← side.getType)))) ", "}"
      catch _ =>
        saved.restore
        return .refused m!"`{rule}` does not apply to the conditioning"

/-! ### The charged-region rule -/

/-- A threshold likelihood's purity and bound, with the threshold and the two
proofs `ChargedRegion.uniformBelow` asks: the threshold is positive, and the
likelihood is positive below it. -/
structure ThresholdFacts where
  pure : Expr
  bounded : Expr
  upper : Expr
  charged : Expr
  positive : Expr

/-- One step from a likelihood down to its threshold test. -/
inductive ThresholdStep where
  /-- `toNNReal v`: a real, clamped. -/
  | clamp
  /-- `toNNReal (nnrealToReal w)`: a weight read as a real and clamped back. -/
  | roundTrip

/-- A threshold test `ite (draw < literal) left right`, reached beneath the
steps, outermost first. `real` says the test is a real value, not a weight. -/
structure ThresholdTest where
  steps : List ThresholdStep
  test : Expr
  condition : Expr
  left : Expr
  literal : Expr
  real : Bool

/-- The refusal line for a likelihood that is no threshold test. -/
def notThreshold : MessageData :=
  m!"finds no threshold test: the condition is not a threshold on the draw"

/-- Whether a prior is the uniform draw: `Uniform` as written, or the
primitive it applies. -/
def uniformPrior (prior : Expr) : MetaM Bool := do
  let prior := (← instantiateMVars prior).consumeMData
  if prior.isAppOf ``Ch.Uniform then
    return true
  let (``Ch.Phrase.prim, #[_, primitive, _]) := (← whnfR prior).getAppFnArgs | return false
  return (← whnfR primitive).isConstOf ``Ch.Prim.uniform

/-- A phrase's purity, by evaluation of its admission. -/
def purity? (phrase : Expr) : MetaM (Option Expr) := do
  let proof ← mkFreshExprMVar (← mkAppM ``Ch.Pure #[phrase])
  try
    let goals ← proof.mvarId!.apply (← mkConstWithFreshMVarLevels ``rfl)
    unless goals.isEmpty do return none
    return some (← instantiateMVars proof)
  catch _ => return none

/-- A proposition's proof by one tactic on a fresh goal, or nothing. -/
def closedBy? (proposition : Expr) (tactic : TSyntax `tactic) : TacticM (Option Expr) := do
  let proof ← mkFreshExprMVar proposition
  let saved ← getGoals
  let closed ← try
      setGoals [proof.mvarId!]
      evalTactic tactic
      pure (← getGoals).isEmpty
    catch _ => pure false
  setGoals saved
  unless closed do
    return none
  return some (← instantiateMVars proof)

/-- A closed proposition's proof by kernel evaluation, or nothing. -/
def decided? (proposition : Expr) : TacticM (Option Expr) := do
  closedBy? proposition (← `(tactic| decide +kernel))

/-- A value's range with the proof `rangeOf value (Box.unknown _) = some range`,
which kernel evaluation checks. -/
def rangeFact? (value : Expr) : TacticM (Option (Expr × Expr)) := do
  let some range ← readRange? value | return none
  let some context ← valueContext? value | return none
  let range := range.toExpr
  let known ← mkEq (← mkAppM ``rangeOf #[value, ← mkAppM ``Box.unknown #[context]])
    (← mkAppM ``Option.some #[range])
  let some proof ← decided? known | return none
  return some (range, proof)

/-- Reach a likelihood's threshold test, `ite (draw < literal) left right`:
peel `toNNReal` and `nnrealToReal` down to the test, then read its condition
as `binary intervalLt (var head) (interval literal)`. Each peel, and each
unfolding of a named phrase on the way to the test or within its condition,
spends one step of fuel. `test?` is the test once reached, with its condition
and first branch as written. -/
partial def thresholdTest (value : Expr) (fuel : Nat) (steps : List ThresholdStep := [])
    (real : Bool := false) (test? : Option (Expr × Expr × Expr) := none) :
    TacticM (Except MessageData ThresholdTest) := do
  let reduced ← whnfR value
  match test?, reduced.getAppFnArgs with
  | some (test, condition, left), (``Ch.Phrase.binary, #[_, _, _, _, op, draw, bound]) =>
      unless (← whnfR op).isConstOf ``Ch.BinaryOp.intervalLt do
        return .error notThreshold
      let (``Ch.Phrase.var, #[_, _, drawn]) := (← whnfR draw).getAppFnArgs
        | return .error notThreshold
      unless (← whnfR drawn).isAppOf ``Ch.Var.head do
        return .error notThreshold
      let (``Ch.Phrase.interval, #[_, literal]) := (← whnfR bound).getAppFnArgs
        | return .error notThreshold
      return .ok { steps, test, condition, left, literal, real }
  | none, (``Ch.Phrase.ite, #[_, _, condition, left, _]) =>
      thresholdTest condition fuel steps real (some (reduced, condition, left))
  | none, (``Ch.Phrase.unary, #[_, _, _, op, operand]) =>
      unless fuel > 0 && !real && (← whnfR op).isConstOf ``Ch.UnaryOp.toNNReal do
        return .error notThreshold
      if let (``Ch.Phrase.unary, #[_, _, _, inner, weight]) := (← whnfR operand).getAppFnArgs then
        if (← whnfR inner).isConstOf ``Ch.UnaryOp.nnrealToReal then
          if fuel < 2 then
            return .error notThreshold
          return ← thresholdTest weight (fuel - 2) (steps ++ [.roundTrip])
      thresholdTest operand (fuel - 1) (steps ++ [.clamp]) true
  | _, _ =>
      if fuel == 0 then
        return .error notThreshold
      let some (body, _) ← unfoldNamedOnce? reduced | return .error notThreshold
      thresholdTest body (fuel - 1) steps real test?

/-- Read a threshold likelihood's facts: the test is reached within the fuel,
its first branch has a range above zero, and its literal is above zero. A
literal at zero leaves no region below it. -/
def thresholdFacts (likelihood : Expr) (fuel : Nat := 4) :
    TacticM (Except MessageData ThresholdFacts) := do
  let test ← match ← thresholdTest likelihood fuel with
    | .ok test => pure test
    | .error line => return .error line
  let some context ← valueContext? likelihood | return .error notThreshold
  let (``List.cons, #[_, _, outer]) := (← whnfR context).getAppFnArgs
    | return .error notThreshold
  let some (_, known) ← rangeFact? likelihood
    | return .error m!"finds no range for the likelihood to bound it"
  let some likelihoodPure ← purity? likelihood | return .error m!"finds the likelihood impure"
  let some testPure ← purity? test.test | return .error m!"finds the threshold test impure"
  let some conditionPure ← purity? test.condition | return .error m!"finds the condition impure"
  let some leftPure ← purity? test.left | return .error m!"finds the first branch impure"
  let noRange := m!"finds no range above zero for the branch below the threshold"
  let some (leftRange, leftKnown) ← rangeFact? test.left | return .error noRange
  let some leftPositive ← decided?
      (← mkAppM ``LT.lt #[toExpr (0 : Rat), ← mkAppM ``Range.low #[leftRange]])
    | return .error noRange
  let literal ← mkAppM ``Problib.Probability.NNRat.val
    #[← mkAppM ``Ch.IntervalLiteral.value #[test.literal]]
  let some literalPositive ← decided? (← mkAppM ``LT.lt #[toExpr (0 : Rat), literal])
    | return .error m!"finds the threshold zero, so the region below it has no mass"
  let environment ← mkAppM ``Ch.Env #[mkConst ``Ch.Semantics.base, outer]
  let upper ← withLocalDeclD `input environment fun input => do
    mkLambdaFVars #[input] (← mkAppM ``Ch.Semantics.intervalLiteral #[test.literal])
  let charged ← withLocalDeclD `input environment fun input => do
    mkLambdaFVars #[input] (← mkAppM ``intervalLiteral_positive #[test.literal, literalPositive])
  let partial_ ← mkAppOptM ``ite_below #[none, none, none, none, none, some testPure,
    some conditionPure, some leftPure, some upper]
  let readsType := (← whnf (← inferType partial_)).bindingDomain!
  let some reads ← closedBy? readsType (← `(tactic| (intro _ _; rfl)))
    | return .error notThreshold
  let holds ← mkAppM ``Ch.Ty.denote #[(← whnf (← inferType test.left)).appArg!.appArg!,
    mkConst ``Ch.Semantics.base]
  let (holds, leftHolds) ← withLocalDeclD `value holds fun value => do
    if test.real then
      return (← mkLambdaFVars #[value] (← mkAppM ``Problib.Real.Construction.Dedekind.lt
          #[mkConst ``Problib.Real.Construction.Dedekind.zero, value]),
        ← mkAppM ``zero_lt_ofRange #[leftPure, leftKnown, leftPositive])
    return (← mkLambdaFVars #[value] (← mkAppM ``Problib.Real.NNReal.lt
        #[mkConst ``Problib.Real.NNReal.zero, value]),
      ← mkAppM ``nnreal_zero_lt_ofRange #[leftPure, leftKnown, leftPositive])
  let below ← mkAppN partial_ #[reads, holds, leftHolds] |> inferType
  let positive ← forallTelescope below fun binders conclusion => do
    let mut proof ← mkExpectedTypeHint
      (mkAppN partial_ (#[reads, holds, leftHolds] ++ binders))
      conclusion.headBeta
    for step in test.steps.reverse do
      proof ← match step with
        | .clamp => mkAppM ``toNNReal_zero_lt #[proof]
        | .roundTrip => mkAppM ``clamped_zero_lt #[proof]
    mkLambdaFVars binders proof
  let bounded ← mkAppM ``LikelihoodBounded.ofRange #[likelihoodPure, known]
  return .ok { pure := likelihoodPure, bounded, upper, charged, positive }

/-- What the conditioning rule did at one law-side obligation: the rule that
closed it, or the lines of each rule that refused. -/
inductive LawConditionOutcome where
  | closed (rule : Name)
  | refused (lines : Array MessageData)
  | absent

/-- A rule's arguments as metavariables, with those the conditioning supplies
found by binder name and checked by the head of their type. A binder the rule
lacks, names twice or types otherwise is an implementation error, which no
refusal hides. -/
def ruleArguments (rule : Name) (expected : Array (Name × Name)) :
    MetaM (Expr × Array Expr × Array Expr) := do
  let closing ← mkConstWithFreshMVarLevels rule
  let type ← inferType closing
  let binders ← forallTelescope type fun binders _ =>
    binders.mapM fun binder => do
      let declaration ← binder.fvarId!.getDecl
      let head ← forallTelescope declaration.type fun _ body => pure body.getAppFn
      pure (declaration.userName, head.constName?)
  let (arguments, _, _) ← forallMetaTelescope type
  let supplied ← expected.mapM fun (name, head) => do
    let found := binders.filter (·.1 == name)
    unless found.size == 1 do
      throwError "`{rule}` lost binder `{name}`"
    unless found[0]!.2 == some head do
      throwError "`{rule}`'s binder `{name}` is no longer a `{head}`"
    pure arguments[(binders.findIdx? (·.1 == name)).get!]!
  return (closing, arguments, supplied)

/-- The binders the everywhere-positive rule takes from the conditioning. -/
def positiveBinders : Array (Name × Name) :=
  #[(`same, ``Eq), (`pure, ``Ch.Pure), (`bounded, ``LikelihoodBounded),
    (`positive, ``LikelihoodPositive)]

/-- The binders the charged-region rule takes from the conditioning. -/
def chargedBinders : Array (Name × Name) :=
  #[(`same, ``Eq), (`pure, ``Ch.Pure), (`bounded, ``LikelihoodBounded),
    (`evidence, ``ChargedRegion)]

/-- Check both conditioning rules' binders before either runs. -/
def checkConditionRules : MetaM Unit := withoutModifyingState do
  discard <| ruleArguments ``condition_lawNormalizable_of_eq positiveBinders
  discard <| ruleArguments ``condition_lawNormalizable_charged_of_eq chargedBinders

/-- Apply one conditioning rule at a law kernel. The facts fill the rule's
binders in order; the last is built from its type once the others are
assigned, since the charged region's type names the prior's interpretation.
The line says why the rule does not close. -/
def applyRule (goal : MVarId) (rule : Name) (binders : Array (Name × Name))
    (facts : Array Expr) (last : Expr → MetaM Expr) : TacticM (Option MessageData) := do
  let (closing, arguments, found) ← ruleArguments rule binders
  let refusal := m!"`{.ofConstName rule}` does not take the likelihood's facts"
  try
    for (argument, fact) in found.pop.zip facts do
      unless ← isDefEq argument fact do
        return some refusal
    unless ← isDefEq found.back! (← last (← instantiateMVars (← inferType found.back!))) do
      return some refusal
    -- A goal the kernel already named, such as the evidence of a transported
    -- model, is the enclosing derivation's to close.
    let before ← getMVars (← instantiateMVars (← goal.getType))
    let goals := (← goal.apply (mkAppN closing arguments)).filter (!before.contains ·)
    if goals.isEmpty then
      return none
    return some m!"`{.ofConstName rule}` leaves \
      {MessageData.joinSep (← goals.mapM fun side => do
        pure (MessageData.ofExpr (← instantiateMVars (← side.getType)))) ", "}"
  catch error =>
    return some m!"`{.ofConstName rule}` does not apply to the conditioning: {error.toMessageData}"

/-- Close `IsNormalizable (model.kernel input)` at a law kernel for a
conditioning: from its likelihood's bound and positivity at every draw
(`condition_lawNormalizable_of_eq`), or, for a uniform prior, from positivity
below a threshold (`condition_lawNormalizable_charged_of_eq`). Each rule runs
inside one saved state. -/
def closeConditionLaw (goal : MVarId) (program : Expr) : TacticM LawConditionOutcome :=
  goal.withContext do
    let some (prior, likelihood, same) ← conditionSite? program | return .absent
    let positiveRule := ``condition_lawNormalizable_of_eq
    let chargedRule := ``condition_lawNormalizable_charged_of_eq
    let mut lines := #[]
    let saved ← saveState
    let line ← match ← likelihoodFacts likelihood with
      | .error line => pure (some m!"`{.ofConstName positiveRule}` {line}")
      | .ok facts =>
          applyRule goal positiveRule positiveBinders #[same, facts.pure, facts.bounded]
            fun _ => pure facts.positive
    let some line := line | return .closed positiveRule
    lines := lines.push line
    saved.restore
    unless ← uniformPrior prior do
      return .refused lines
    let line ← match ← thresholdFacts likelihood with
      | .error line => pure (some m!"`{.ofConstName chargedRule}` {line}")
      | .ok facts =>
          applyRule goal chargedRule chargedBinders #[same, facts.pure, facts.bounded]
            fun evidence => forallTelescope evidence fun binders _ => do
              mkLambdaFVars binders (← mkAppOptM ``ChargedRegion.uniformBelow
                #[none, none, none, some binders[0]!, none, none, some facts.upper,
                  some facts.charged, some facts.positive])
    let some line := line | return .closed chargedRule
    saved.restore
    return .refused (lines.push line)

/-! ### Rejection's bound from a ceiling -/

/-- The operand of `unary op operand` when `op` is the named operation. -/
def unaryOperand? (op : Name) (value : Expr) : MetaM (Option Expr) := do
  let (``Ch.Phrase.unary, #[_, _, _, found, operand]) := (← whnfR value).getAppFnArgs
    | return none
  unless (← whnfR found).isConstOf op do
    return none
  return some operand

/-- Whether a likelihood is a positive call with a registered ceiling that reads
no draw at the call, `positiveToNNReal (f.subst σ)`, which bounds it. -/
def ceilingBounds (likelihood : Expr) : TacticM Bool := do
  let some operand ← unaryOperand? ``Ch.UnaryOp.positiveToNNReal likelihood | return false
  return (← callCeiling? operand) matches .ok _

/-- The `ChurchBound` of a clamped positive call, `nnrealToReal (positiveToNNReal
(f.subst σ))`, from the registered ceiling at `f` read at the caller's scope.
The value's and the ceiling's measurability are left as premises. -/
def ceilingBound (weight : Expr) : TacticM Bool := do
  let some likelihood ← unaryOperand? ``Ch.UnaryOp.nnrealToReal weight | return false
  let some operand ← unaryOperand? ``Ch.UnaryOp.positiveToNNReal likelihood | return false
  let .ok ceiling ← callCeiling? operand | return false
  let boundPure ← mkAppM ``CeilingFact.call_pure
    #[ceiling.fact, ceiling.unfolds, ceiling.call, ceiling.callPure, ceiling.outer, ceiling.reads]
  let dominates ← mkAppM ``CeilingFact.call_bound
    #[ceiling.fact, ceiling.unfolds, ceiling.call, ceiling.callPure, ceiling.outer, ceiling.reads,
      ceiling.valuePure, boundPure]
  let valuePure ← Term.exprToSyntax ceiling.valuePure
  let bound ← Term.exprToSyntax ceiling.bound
  let boundPure ← Term.exprToSyntax boundPure
  let dominates ← Term.exprToSyntax dominates
  try commitWhen do
    evalTactic (← `(tactic| refine RePPL.Ag.Continuous.ChurchBound.ofCeiling
      (valuePure := $valuePure) ?_ $bound (ceilingPure := $boundPure) ?_ $dominates))
    return true
  catch _ => return false

end Reading

end RePPL.Ag.Continuous
