module
import RePPL.Ch.Syntax.Type.WalkSimp

public import Lean.Meta.Tactic.Apply
public import Lean.Meta.Eqns
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Density.Registry
public import RePPL.Inference.Density.Likelihood.Threshold
public import RePPL.Ch.Syntax.Core
meta import Trust.Claim
meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.SubExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.SubExpr
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Reading a conditioning's mass from its likelihood.

`closeNormalizable` asks this module, after every hypothesis and registered
lemma has failed, whether the program is a conditioning `condition prior w`
whose likelihood it can bound and show positive.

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

namespace RePPL.Inference.Derive.Bracket.Likelihood

open Lean Meta Elab Tactic
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Measurable.Substitution

variable {context : Ctx} {ty : Ty}

/-! ### Laws of call substitutions -/

/-- A phrase moved beneath the binders `drawn`, newest first. -/
def weakenAll {judgment : Judgment} :
    (drawn : List Ty) → Phrase context judgment → Phrase (drawn ++ context) judgment
  | [], phrase => phrase
  | bound :: rest, phrase => (weakenAll rest phrase).weaken bound

/-- A call reads its arguments at the peak's parameters, beneath the binders,
where each argument does: the newest parameter, then the rest. -/
@[trust_claim] theorem reads_cons_beneath (drawn : List Ty) {Δg Δ : Ctx} {bound : Ty}
    {inner : Syntax.Binding.Assignment Δ Δg} {outer : Syntax.Binding.Assignment context Δg}
    {parameter : Val Δ bound} {value : Val context bound}
    (call : Syntax.Binding.Substitution Δ (drawn ++ context))
    (head : parameter.subst call = weakenAll drawn value)
    (tail : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner.substitution boundVar).subst call = weakenAll drawn (outer.substitution boundVar)) :
    ∀ {τ : Ty} (boundVar : Var (bound :: Δg) τ),
      ((Syntax.Binding.Assignment.cons parameter inner).substitution boundVar).subst call =
        weakenAll drawn ((Syntax.Binding.Assignment.cons value outer).substitution boundVar)
  | _, .head => head
  | _, .tail boundVar => tail boundVar

/-- A peak with no parameters reads nothing. -/
@[trust_claim] theorem reads_nil_beneath (drawn : List Ty) {Δ : Ctx}
    (inner : Syntax.Binding.Substitution [] Δ) (outer : Syntax.Binding.Substitution [] context)
    (call : Syntax.Binding.Substitution Δ (drawn ++ context)) :
    ∀ {τ : Ty} (boundVar : Var [] τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar) :=
  fun boundVar => nomatch boundVar

/-- What a peak reads through its call's environment, read through the
assignment that environment is. -/
@[trust_claim] theorem reads_of_same (drawn : List Ty) {Δg Δ : Ctx}
    {inner : Syntax.Binding.Substitution Δg Δ} {arguments : Syntax.Binding.Assignment Δ Δg}
    {outer : Syntax.Binding.Substitution Δg context}
    {call : Syntax.Binding.Substitution Δ (drawn ++ context)}
    (same : @inner = @Syntax.Binding.Assignment.substitution Δg Δ arguments)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (arguments.substitution boundVar).subst call = weakenAll drawn (outer boundVar)) :
    ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar) := by
  subst same
  exact reads

/-- Every value an assignment writes is pure where each argument is. -/
@[trust_claim] theorem pure_cons {Δ Γ : Ctx} {bound : Ty} {rest : Syntax.Binding.Assignment Γ Δ}
    {argument : Val Γ bound}
    (restPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (rest.substitution boundVar))
    (argumentPure : Pure argument) :
    ∀ {τ : Ty} (boundVar : Var (bound :: Δ) τ),
      Pure ((Syntax.Binding.Assignment.cons argument rest).substitution boundVar)
  | _, .head => argumentPure
  | _, .tail boundVar => restPure boundVar

/-- A substitution out of the empty context has no entry to check. -/
@[trust_claim] theorem pure_nil {Γ : Ctx} (rest : Syntax.Binding.Substitution [] Γ) :
    ∀ {τ : Ty} (boundVar : Var [] τ), Pure (rest boundVar) :=
  fun boundVar => nomatch boundVar

/-- A call's environment is pure where the assignment it is is. -/
@[trust_claim] theorem pure_of_same {Δ Γ : Ctx} {call : Syntax.Binding.Substitution Δ Γ}
    {arguments : Syntax.Binding.Assignment Γ Δ}
    (same : @call = @Syntax.Binding.Assignment.substitution Δ Γ arguments)
    (pure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (arguments.substitution boundVar)) :
    ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar) := by
  subst same
  exact pure

namespace Reading

/-! ### The named program, unfolded once -/

def unfoldNamedValueOnce? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  unless ← Density.Registry.namedProgram program do return none
  let .const name levels := program | return none
  if (``Code).isPrefixOf name then return none
  let some equation ← getUnfoldEqnFor? name (nonRec := true) | return none
  let proof := mkConst equation levels
  let some (_, _, body) := (← inferType proof).eq? | return none
  return some (body, proof)

def conditionSite? (program : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let view ← Surface.Program.View.ProgramView.condition 32 program (sourceDefinitions := true)
  if view.exhausted then throwError "derive: source view exhausted 32 expansions at {view.source}"
  let (``Code.condition, #[_, _, prior, likelihood]) := view.program.getAppFnArgs | return none
  return some (prior, likelihood, view.equation)

/-! ### Reading a value at the caller's scope -/

/-- The variable below the draw that a variable of the draw's scope names, or
none at the draw itself. -/
def lowerVar? (boundVar : Expr) : MetaM (Option Expr) := do
  match (← whnfR boundVar).getAppFnArgs with
  | (``Var.tail, #[_, _, _, below]) => return some below
  | _ => return none

/-- Whether a value is built from constructors alone, with no call: its
purity is then computed on the value itself, in time bounded by its size. -/
partial def callFree (value : Expr) : MetaM Bool := do
  let value ← whnfR value
  let .const name _ := value.getAppFn | return false
  unless (``Phrase).isPrefixOf name && (← getConstInfo name).isCtor do
    return false
  for argument in value.getAppArgs do
    if let (``Phrase, _) := (← whnfR (← inferType argument)).getAppFnArgs then
      unless ← callFree argument do
        return false
  return true

/-- A value of the draw's scope `ty :: context` read as one of `context`, when
it reads no draw: its variables below the draw are renamed down, and the
draw refuses. Only constructors are read, by their own arguments: a call or a
binder refuses, so the value's weakening is its argument by the equations of
`rename` alone, one per node. -/
partial def lowerValue? (outer value : Expr) : MetaM (Option Expr) := do
  let value ← whnfR value
  let .const name levels := value.getAppFn | return none
  unless (``Phrase).isPrefixOf name && (← getConstInfo name).isCtor do
    return none
  let arguments := value.getAppArgs
  if name == ``Phrase.var then
    let #[_, ty, boundVar] := arguments | return none
    let some below ← lowerVar? boundVar | return none
    return some (mkAppN (.const name levels) #[outer, ty, below])
  let some scope := arguments[0]? | return none
  let mut lowered := #[outer]
  for argument in arguments[1:] do
    if let (``Phrase, #[childScope, _]) := (← whnfR (← inferType argument)).getAppFnArgs then
      unless ← isDefEq childScope scope do
        return none
      let some below ← lowerValue? outer argument | return none
      lowered := lowered.push below
    else
      lowered := lowered.push argument
  let result := mkAppN (.const name levels) lowered
  try
    Meta.check result
    return some result
  catch _ => return none

/-! ### The ceiling at a call -/

/-- A registered ceiling read at one call beneath the binders `drawn`: the proofs
`LikelihoodBounded.ofCallCeiling`, `ChurchBound.ofCeiling` and the mass ceilings
take, and the bound `peak.subst outer` at the scope below the binders. -/
structure CallCeiling where
  fact : Expr
  unfolds : Expr
  drawn : Expr
  call : Expr
  callPure : Expr
  outer : Expr
  reads : Expr
  valuePure : Expr
  bound : Expr

/-- A phrase's environment as the assignment it is, written over nothing:
the assignment, a proof that the environment is its substitution, the
assignment at its bottom, and its levels oldest first, each with the
assignment beneath it and the value it writes. -/
def writtenOverNothing? (under : Surface.Under) : Option (Expr × Expr × Expr × Array (Expr × Expr)) := do
  let (arguments, same) := Surface.Under.assignment under.source under.target under.environment
  let (bottom, levels) ← Surface.Under.levels arguments
  let .empty := Surface.Under.baseOf bottom | none
  return (arguments, same, bottom, levels)

/-- The position of a variable from the newest binder. -/
partial def varIndex? (boundVar : Expr) : MetaM (Option Nat) := do
  match (← whnfR boundVar).getAppFnArgs with
  | (``Var.head, _) => return some 0
  | (``Var.tail, #[_, _, _, below]) => return (← varIndex? below).map (· + 1)
  | _ => return none

/-- One argument's purity, computed on the argument alone. The argument has
no call (`callFree`), so the computation is bounded by its size. -/
def argumentPure? (argument : Expr) : MetaM (Option Expr) := do
  unless ← callFree argument do return none
  let proof ← mkFreshExprMVar (← mkAppM ``Syntax.Core.Pure #[argument])
  try
    let goals ← proof.mvarId!.apply (← mkConstWithFreshMVarLevels ``rfl)
    unless goals.isEmpty do return none
    return some (← instantiateMVars proof)
  catch _ => return none

/-- The binders `drawn`, newest first, as a list term. -/
def drawnList (drawn : List Expr) : MetaM Expr := mkListLit (mkConst ``Ty) drawn

/-- A value of the scope `drawn ++ outerScope` read as one of `outerScope`,
when it reads none of the binders: `lowerValue?` once per binder. -/
def lowerBeneath? (scopes : List Expr) (value : Expr) : MetaM (Option Expr) := do
  let mut current := value
  for scope in scopes do
    let some below ← lowerValue? scope current | return none
    current := below
  return some current

/-- Prove one argument read below the binders, `parameter.subst call =
weakenAll drawn value`, by the equations of `subst`, of the call's
substitution, of `weakenAll` and of `rename`. -/
def readsBeneath? (goalType : Expr) : TacticM (Option Expr) := do
  let proof ← mkFreshExprMVar goalType
  let saved ← getGoals
  try
    setGoals [proof.mvarId!]
    evalTactic (← `(tactic| simp only [phrase_walk, RePPL.Ch.Syntax.Binding.Substitution.call_head,
      RePPL.Ch.Syntax.Binding.Substitution.call_tail, RePPL.Ch.Syntax.Binding.Assignment.substitution_apply,
      RePPL.Ch.Syntax.Binding.Assignment.get_cons_head, RePPL.Ch.Syntax.Binding.Assignment.get_cons_tail,
      RePPL.Ch.Syntax.Binding.Assignment.get_base,
      RePPL.Inference.Derive.Bracket.Likelihood.weakenAll, RePPL.Ch.Syntax.Core.Phrase.weaken,
      RePPL.Ch.Syntax.Binding.Renaming.weaken]))
    let left ← getGoals
    setGoals saved
    unless left.isEmpty do return none
    return some (← mkExpectedTypeHint (← instantiateMVars proof) goalType)
  catch _ =>
    setGoals saved
    return none

/-- The registered ceiling at a call `value` of a named Church function beneath
the binders `drawn`, read at the scope below them, or the one line that says why
not. `scopes` are the scopes below each binder, newest first, ending at the
program's scope `outerScope`. The line names `value` as `subject` and a binder
as `draw`. -/
def callCeilingBeneath (value : Expr) (subject draw : MessageData) (drawn scopes : List Expr)
    (outerScope : Expr) : TacticM (Except MessageData CallCeiling) := do
  let value := (← instantiateMVars value).consumeMData
  let some called := Surface.Under.read? value
    | return .error m!"finds no bound on {subject}, which is not a call of a named Church \
        function"
  let call := called.environment
  let some head ← Density.Registry.termHead? called.body.consumeMData
    | return .error m!"finds no bound on {subject}, whose function has no name"
  let name := MessageData.ofConstName head
  let some entry := (← Density.Registry.consultFor .ceiling head)[0]?
    | return .error m!"finds no bound on {subject}: no `@[church]` ceiling is registered for \
        `{name}`"
  let fact ← mkConstWithFreshMVarLevels entry.declName
  let (``Density.Likelihood.CeilingFact, #[_, _, ceiling]) := (← whnfR (← inferType fact)).getAppFnArgs
    | return .error m!"`{MessageData.ofConstName entry.declName}` is not a ceiling"
  let some (ceilingBody, unfolds) ← unfoldNamedValueOnce? ceiling
    | return .error m!"the ceiling of `{name}` is not a named program"
  let some ceilingCall := Surface.Under.read? ceilingBody.consumeMData
    | return .error m!"the ceiling of `{name}` is not a call of a peak"
  let peak := ceilingCall.body.consumeMData
  let some (_, innerSame, innerBottom, innerLayers) := writtenOverNothing? ceilingCall
    | return .error m!"the ceiling of `{name}` calls its peak through a substitution that is \
        not a call's"
  let some (_, callSame, callBottom, callLayers) := writtenOverNothing? called
    | return .error m!"the call of `{name}` is not read as its arguments"
  let drawnTerm ← drawnList drawn
  -- Each argument the peak reads, read below every binder.
  let mut outerArguments ← mkAppOptM ``Syntax.Binding.Assignment.nil #[some outerScope]
  let mut readsBelow ← mkAppOptM ``reads_nil_beneath
    #[some outerScope, some drawnTerm, none,
      some (← mkAppM ``Syntax.Binding.Assignment.substitution #[innerBottom]),
      some (← mkAppM ``Syntax.Binding.Assignment.substitution #[outerArguments]), some call]
  for (_, parameter) in innerLayers do
    let (``Phrase.var, #[_, _, boundVar]) := (← whnfR parameter).getAppFnArgs
      | return .error m!"the ceiling of `{name}` calls its peak at an entry that is not a \
          parameter of `{name}`"
    let some index ← varIndex? boundVar
      | return .error m!"the ceiling of `{name}` reads a parameter it does not name"
    let some (_, argument) := callLayers[callLayers.size - 1 - index]?
      | return .error m!"the call of `{name}` has no argument at its parameter {index}"
    let some below ← lowerBeneath? scopes argument
      | return .error m!"the ceiling of `{name}` reads its argument {index}, which reads \
          {draw}, so no bound holds at every draw"
    let some proof ← readsBeneath? (← mkEq (← mkAppM ``Phrase.subst #[parameter, call])
        (← mkAppOptM ``weakenAll #[some outerScope, none, some drawnTerm, some below]))
      | return .error m!"argument {index} of `{name}` is not read as its weakening"
    readsBelow ← mkAppOptM ``reads_cons_beneath
      #[some outerScope, some drawnTerm, none, none, none, none, none, none, none, some call,
        some proof, some readsBelow]
    outerArguments ← mkAppM ``Syntax.Binding.Assignment.cons #[below, outerArguments]
  let reads ← mkAppM ``reads_of_same #[drawnTerm, innerSame, readsBelow]
  let outer ← mkAppM ``Syntax.Binding.Assignment.substitution #[outerArguments]
  -- Every argument of the call is pure, computed on the argument.
  let mut argumentsPure ← mkAppM ``pure_nil #[← mkAppM ``Syntax.Binding.Assignment.substitution #[callBottom]]
  for h : position in [0:callLayers.size] do
    let (_, argument) := callLayers[position]
    let some argumentPure ← argumentPure? argument
      | return .error m!"argument {callLayers.size - 1 - position} of `{name}` is a call, and \
          the rule reads arguments built from variables, literals and Church operations"
    argumentsPure ← mkAppM ``pure_cons #[argumentsPure, argumentPure]
  let callPure ← mkAppM ``pure_of_same #[callSame, argumentsPure]
  let valuePure ← mkAppM ``subst_pure
    #[← mkAppM ``Density.Likelihood.CeilingFact.value_pure #[fact], call, callPure]
  let bound ← mkAppM ``Phrase.subst #[peak, outer]
  return .ok { fact, unfolds, drawn := drawnTerm, call, callPure, outer, reads, valuePure, bound }

/-- The registered ceiling at a call `value` of a named Church function, read
at the caller's scope beneath its one draw, or the one line that says why not. -/
def callCeiling? (value : Expr) : TacticM (Except MessageData CallCeiling) := do
  let value := (← instantiateMVars value).consumeMData
  let (``Phrase, #[scope, _]) := (← whnfR (← inferType value)).getAppFnArgs
    | return .error m!"finds no scope for the likelihood"
  let (``List.cons, #[_, drawType, outerScope]) := (← whnfR scope).getAppFnArgs
    | return .error m!"the likelihood is not read beneath a draw"
  callCeilingBeneath value m!"the likelihood" m!"the draw" [drawType] [outerScope] outerScope

/-! ### The conditioning rule -/

/-- A likelihood's purity, bound and positivity, as proofs. -/
structure LikelihoodFacts where
  pure : Expr
  bounded : Expr
  positive : Expr

/-- Canonical safety evidence for the value already read by a rule. The
constructor requires `NotCode`, so this never supplies safety for code. -/
def pureValueSafe (value purity : Expr) : MetaM Expr := do
  mkAppOptM ``Meaning.Safe.of_pure
    #[none, none, some value, none, some purity, some (← Density.Registry.wholeSpace value)]

/-- The positivity line, for a likelihood no rule shows positive. -/
def noPositivity : MessageData :=
  m!"finds no positivity for the likelihood: a `toNNReal` of a positive \
    value, or a nonzero constant, is positive"

def isWiden (op : Expr) (source target : Name) : MetaM Bool := do
  let (``UnaryOp.widen, #[domain, codomain, _]) := (← whnfR op).getAppFnArgs
    | return false
  return (← whnfR domain).isConstOf source && (← whnfR codomain).isConstOf target

/-- Read a likelihood's facts from its shape at reducible transparency, or the
one line naming the fact that is missing. -/
partial def likelihoodFacts (likelihood : Expr) (fuel : Nat := 4) :
    TacticM (Except MessageData LikelihoodFacts) := do
  if fuel == 0 then return .error noPositivity
  let reduced ← whnfR likelihood
  match reduced.getAppFnArgs with
  | (``Phrase.literal, #[scope, _, form, literal]) =>
      let (``LiteralForm.real, #[_, domain]) := (← whnfR form).getAppFnArgs
        | return .error noPositivity
      unless (← whnfR domain).isConstOf ``Domain.nonneg do
        return .error noPositivity
      let weight ← mkAppM ``Domain.RatIn.toNNRat #[literal]
      let (``List.cons, #[_, drawType, outerScope]) := (← whnfR scope).getAppFnArgs
        | return .error noPositivity
      let purity ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
        (← mkAppM ``Syntax.Core.Pure #[reduced])
      let safe ← pureValueSafe reduced purity
      let bounded ← mkAppOptM ``Density.Likelihood.LikelihoodBounded.nnrat
        #[some outerScope, some drawType, some weight, some safe]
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
      let positive ← mkAppOptM ``Density.Likelihood.LikelihoodPositive.nnrat
        #[some outerScope, some drawType, some weight, some (← instantiateMVars nonzero),
          some safe]
      return .ok { pure := purity, bounded, positive }
  | (``Phrase.unary, #[_, _, _, op, operand]) =>
      let op ← whnfR op
      if ← isWiden op ``Domain.positive ``Domain.nonneg then
        match ← callCeiling? operand with
        | .ok ceiling =>
            let bounded ← mkAppM ``Density.Likelihood.LikelihoodBounded.ofCallCeiling
              #[ceiling.fact, ceiling.unfolds, ceiling.call, ceiling.callPure, ceiling.outer,
                ceiling.reads, ceiling.valuePure]
            let valueSafe ← pureValueSafe operand ceiling.valuePure
            let likelihoodSafe ← pureValueSafe reduced ceiling.valuePure
            let positive ← mkAppM ``Density.Likelihood.LikelihoodPositive.positiveToNNReal
              #[valueSafe, likelihoodSafe]
            return .ok { pure := ceiling.valuePure, bounded, positive }
        | .error line =>
            -- A call-free value with a range is bounded by its range.
            unless ← callFree operand do return .error line
            let some purity ← argumentPure? operand | return .error line
            let some range ← Density.Range.readRange? reduced | return .error line
            let known ← mkFreshExprMVar (← mkEq
              (← mkAppM ``Density.Range.Interval.rangeOf #[reduced, ← mkAppM ``Density.Range.Interval.Box.unknown
                #[(← Density.Range.valueContext? reduced).getD (mkConst ``List.nil [Level.zero])]])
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
            let bounded ← mkAppM ``Density.Likelihood.LikelihoodBounded.ofRange
              #[purity, ← instantiateMVars known]
            let valueSafe ← pureValueSafe operand purity
            let likelihoodSafe ← pureValueSafe reduced purity
            let positive ← mkAppM ``Density.Likelihood.LikelihoodPositive.positiveToNNReal
              #[valueSafe, likelihoodSafe]
            return .ok { pure := purity, bounded, positive }
      if op.isConstOf ``UnaryOp.clamp then
        if let (``Phrase.unary, #[_, _, _, inner, nonnegative]) :=
            (← whnfR operand).getAppFnArgs then
          if ← isWiden inner ``Domain.nonneg ``Domain.all then
            match ← likelihoodFacts nonnegative (fuel - 1) with
            | .ok facts =>
                let clampedSafe ← pureValueSafe reduced facts.pure
                return .ok {
                  pure := facts.pure
                  bounded := ← mkAppM ``Density.Likelihood.LikelihoodBounded.clamped #[facts.bounded, clampedSafe]
                  positive := ← mkAppM ``Density.Likelihood.LikelihoodPositive.clamped #[facts.positive, clampedSafe] }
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
  if prior.isAppOf ``Uniform then return true
  let (``Phrase.prim, #[_, primitive, _]) := (← whnfR prior).getAppFnArgs | return false
  return (← whnfR primitive).isConstOf ``Prim.uniform

/-- A phrase's purity, by evaluation of its admission. -/
def purity? (phrase : Expr) : MetaM (Option Expr) := do
  let proof ← mkFreshExprMVar (← mkAppM ``Syntax.Core.Pure #[phrase])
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
  unless closed do return none
  return some (← instantiateMVars proof)

/-- A closed proposition's proof by kernel evaluation, or nothing. -/
def decided? (proposition : Expr) : TacticM (Option Expr) := do
  closedBy? proposition (← `(tactic| decide +kernel))

/-- A value's range with the proof `rangeOf value (Box.unknown _) = some range`,
which kernel evaluation checks. -/
def rangeFact? (value : Expr) : TacticM (Option (Expr × Expr)) := do
  let some range ← Density.Range.readRange? value | return none
  let some context ← Density.Range.valueContext? value | return none
  let range := range.toExpr
  let known ← mkEq (← mkAppM ``Density.Range.Interval.rangeOf #[value, ← mkAppM ``Density.Range.Interval.Box.unknown #[context]])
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
  | some (test, condition, left), (``Phrase.binary, #[_, _, _, _, op, draw, bound]) =>
      let (``BinaryOp.lt, #[domain]) := (← whnfR op).getAppFnArgs
        | return .error notThreshold
      unless (← whnfR domain).isConstOf ``Domain.unitInterval do
        return .error notThreshold
      let (``Phrase.var, #[_, _, drawn]) := (← whnfR draw).getAppFnArgs
        | return .error notThreshold
      unless (← whnfR drawn).isAppOf ``Var.head do
        return .error notThreshold
      let (``Phrase.literal, #[_, _, form, literal]) := (← whnfR bound).getAppFnArgs
        | return .error notThreshold
      let (``LiteralForm.real, #[_, domain]) := (← whnfR form).getAppFnArgs
        | return .error notThreshold
      unless (← whnfR domain).isConstOf ``Domain.unitInterval do
        return .error notThreshold
      return .ok { steps, test, condition, left, literal, real }
  | none, (``Phrase.ite, #[_, _, condition, left, _]) =>
      thresholdTest condition fuel steps real (some (reduced, condition, left))
  | none, (``Phrase.unary, #[_, _, _, op, operand]) =>
      unless fuel > 0 && !real && (← whnfR op).isConstOf ``UnaryOp.clamp do
        return .error notThreshold
      if let (``Phrase.unary, #[_, _, _, inner, weight]) := (← whnfR operand).getAppFnArgs then
        if ← isWiden inner ``Domain.nonneg ``Domain.all then
          if fuel < 2 then return .error notThreshold
          return ← thresholdTest weight (fuel - 2) (steps ++ [.roundTrip])
      thresholdTest operand (fuel - 1) (steps ++ [.clamp]) true
  | _, _ =>
      if fuel == 0 then return .error notThreshold
      let some (body, _) ← unfoldNamedValueOnce? reduced | return .error notThreshold
      thresholdTest body (fuel - 1) steps real test?

/-- The named phrases `value` unfolds through, outermost first, until a
constructor or the fuel's end: what a proof about its evaluation must unfold
before the evaluator's arm equations apply. -/
partial def namedHeads (value : Expr) (fuel : Nat) (names : Array Name := #[]) :
    MetaM (Array Name) := do
  if fuel == 0 then return names
  let reduced ← whnfR value
  let .const name _ := reduced | return names
  let some (body, _) ← unfoldNamedValueOnce? reduced | return names
  namedHeads body (fuel - 1) (names.push name)

/-- Read a threshold likelihood's facts: the test is reached within the fuel,
its first branch has a range above zero, and its literal is above zero. A
literal at zero leaves no region below it. -/
def thresholdFacts (likelihood : Expr) (fuel : Nat := 4) :
    TacticM (Except MessageData ThresholdFacts) := do
  let test ← match ← thresholdTest likelihood fuel with
    | .ok test => pure test
    | .error line => return .error line
  let some context ← Density.Range.valueContext? likelihood | return .error notThreshold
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
      (← mkAppM ``LT.lt #[toExpr (0 : Rat), ← mkAppM ``Density.Range.Interval.Range.low #[leftRange]])
    | return .error noRange
  let literal ← mkAppM ``Subtype.val #[test.literal]
  let some literalPositive ← decided? (← mkAppM ``LT.lt #[toExpr (0 : Rat), literal])
    | return .error m!"finds the threshold zero, so the region below it has no mass"
  let environment ← mkAppM ``Env #[mkConst ``Carrier.Base.base, outer]
  let upper ← withLocalDeclD `input environment fun input => do
    mkLambdaFVars #[input] (← mkAppM ``Carrier.Uniform.intervalLiteral #[test.literal])
  let charged ← withLocalDeclD `input environment fun input => do
    mkLambdaFVars #[input] (← mkAppM ``Density.Likelihood.Threshold.intervalLiteral_positive #[test.literal, literalPositive])
  let partial_ ← mkAppOptM ``Density.Likelihood.Threshold.ite_below #[none, none, none, none, none, some testPure,
    some conditionPure, some leftPure, some upper]
  let readsType := (← whnf (← inferType partial_)).bindingDomain!
  -- The condition reads the draw only through the evaluator, so the proof
  -- unfolds its named phrases and applies the arm equations. `simp` rewrites
  -- each name beneath the condition's purity proof, which `unfold` cannot.
  let evaluated ← `(tactic| simp only [$(mkIdent `phrase_eval):ident, RePPL.Ch.Syntax.Core.Var.get] <;> rfl)
  let readsTactic ← (← namedHeads test.condition fuel).foldrM (init := evaluated)
    fun name tactic => `(tactic| (simp only [$(mkIdent name):ident]; $tactic))
  let readsTactic ← `(tactic| (intro _ _; $readsTactic))
  let some reads ← closedBy? readsType readsTactic
    | return .error notThreshold
  let holds ← mkAppM ``Ty.denote #[(← whnf (← inferType test.left)).appArg!.appArg!,
    mkConst ``Carrier.Base.base]
  let (holds, leftHolds) ← withLocalDeclD `value holds fun value => do
    if test.real then
      return (← mkLambdaFVars #[value] (← mkAppM ``Probability.Real.Construction.Dedekind.lt
          #[mkConst ``Probability.Real.Construction.Dedekind.zero, ← mkAppM ``Subtype.val #[value]]),
        ← mkAppM ``Density.Likelihood.Threshold.zero_lt_ofRange #[leftPure, leftKnown, leftPositive])
    return (← mkLambdaFVars #[value] (← mkAppM ``Probability.Real.NNReal.lt
        #[mkConst ``Probability.Real.NNReal.zero, value]),
      ← mkAppM ``Density.Likelihood.Threshold.nnreal_zero_lt_ofRange #[leftPure, leftKnown, leftPositive])
  let below ← mkAppN partial_ #[reads, holds, leftHolds] |> inferType
  let positive ← forallTelescope below fun binders conclusion => do
    let mut proof ← mkExpectedTypeHint
      (mkAppN partial_ (#[reads, holds, leftHolds] ++ binders))
      conclusion.headBeta
    for step in test.steps.reverse do
      proof ← match step with
        | .clamp => mkAppM ``Density.Likelihood.Threshold.toNNReal_zero_lt #[proof]
        | .roundTrip => mkAppM ``Density.Likelihood.Threshold.clamped_zero_lt #[proof]
    mkLambdaFVars binders proof
  let bounded ← mkAppM ``Density.Likelihood.LikelihoodBounded.ofRange #[likelihoodPure, known]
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
  let binders ← forallTelescope type fun binders _ => binders.mapM fun binder => do
    let declaration ← binder.fvarId!.getDecl
    let head ← forallTelescope declaration.type fun _ body => pure body.getAppFn
    pure (declaration.userName, head.constName?)
  let (arguments, _, _) ← forallMetaTelescope type
  let supplied ← expected.mapM fun (name, head) => do
    let found := binders.filter (·.1 == name)
    unless found.size == 1 do throwError "`{rule}` lost binder `{name}`"
    unless found[0]!.2 == some head do
      throwError "`{rule}`'s binder `{name}` is no longer a `{head}`"
    pure arguments[(binders.findIdx? (·.1 == name)).get!]!
  return (closing, arguments, supplied)

/-- The binders the everywhere-positive rule takes from the conditioning. -/
def positiveBinders : Array (Name × Name) :=
  #[(`same, ``Eq), (`pure, ``Syntax.Core.Pure), (`bounded, ``Density.Likelihood.LikelihoodBounded),
    (`positive, ``Density.Likelihood.LikelihoodPositive)]

/-- The binders the charged-region rule takes from the conditioning. -/
def chargedBinders : Array (Name × Name) :=
  #[(`same, ``Eq), (`pure, ``Syntax.Core.Pure), (`bounded, ``Density.Likelihood.LikelihoodBounded),
    (`evidence, ``Density.Likelihood.ChargedRegion)]

/-- Check both conditioning rules' binders before either runs. -/
def checkConditionRules : MetaM Unit := withoutModifyingState do
  discard <| ruleArguments ``Density.Likelihood.condition_lawNormalizable_of_eq positiveBinders
  discard <|
    ruleArguments ``Density.Likelihood.condition_lawNormalizable_charged_of_eq chargedBinders

/-- Apply one conditioning rule at a law kernel. The facts fill the rule's
binders in order; the last is built from its type once the others are
assigned, since the charged region's type names the prior's interpretation.
The line says why the rule does not close. -/
def applyRule (goal : MVarId) (rule : Name) (binders : Array (Name × Name)) (facts : Array Expr)
    (last : Expr → MetaM Expr) : TacticM (Option MessageData) := do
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
    -- The canonical first-order reading carries its body's safety explicitly.
    -- This body is exactly a score of the certified likelihood returning the
    -- sampled variable, so its two constructors need no additional premise.
    let goals ← goals.filterM fun side => side.withContext do
      let type ← instantiateMVars (← side.getType)
      unless type.isAppOf ``Density.Likelihood.ConditionBody do
        return true
      let boundedType ← inferType facts.back!
      unless boundedType.isAppOf ``Density.Likelihood.LikelihoodBounded do
        throwError "conditioning rule lost its bounded likelihood evidence"
      let likelihoodSafe ← Term.exprToSyntax boundedType.appArg!
      let some proof ← closedBy? type (← `(tactic| exact
          ⟨Meaning.Safe.bind (Meaning.Safe.score $likelihoodSafe)
            (Meaning.Safe.ret (Meaning.Safe.var _))⟩))
        | return true
      side.assignChecked proof
      return false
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
    let positiveRule := ``Density.Likelihood.condition_lawNormalizable_of_eq
    let chargedRule := ``Density.Likelihood.condition_lawNormalizable_charged_of_eq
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
              mkLambdaFVars binders (← mkAppOptM ``Density.Likelihood.ChargedRegion.uniformBelow
                #[none, none, none, some binders[0]!, none, none, some facts.upper,
                  some facts.charged, some facts.positive])
    let some line := line | return .closed chargedRule
    saved.restore
    return .refused (lines.push line)

/-! ### Rejection's bound from a ceiling -/

def widenOperand? (source target : Name) (value : Expr) : MetaM (Option Expr) := do
  let (``Phrase.unary, #[_, _, _, op, operand]) := (← whnfR value).getAppFnArgs
    | return none
  unless ← isWiden op source target do
    return none
  return some operand

/-- Whether a likelihood is a positive call with a registered ceiling that reads
no draw at the call, `positiveToNNReal (f.subst σ)`, which bounds it. -/
def ceilingBounds (likelihood : Expr) : TacticM Bool := do
  let some operand ← widenOperand? ``Domain.positive ``Domain.nonneg likelihood | return false
  return (← callCeiling? operand) matches .ok _

/-- The `ChurchBound` of a clamped positive call, `nnrealToReal (positiveToNNReal
(f.subst σ))`, from the registered ceiling at `f` read at the caller's scope.
The value's and the ceiling's measurability are left as premises. -/
def ceilingBound (weight : Expr) : TacticM Bool := do
  let some likelihood ← widenOperand? ``Domain.nonneg ``Domain.all weight | return false
  let some operand ← widenOperand? ``Domain.positive ``Domain.nonneg likelihood | return false
  let .ok ceiling ← callCeiling? operand | return false
  let boundPure ← mkAppM ``Density.Likelihood.CeilingFact.call_pure
    #[ceiling.fact, ceiling.unfolds, ceiling.call, ceiling.callPure, ceiling.outer, ceiling.reads]
  let dominates ← mkAppM ``Density.Likelihood.CeilingFact.call_bound
    #[ceiling.fact, ceiling.unfolds, ceiling.call, ceiling.callPure, ceiling.outer, ceiling.reads,
      ceiling.valuePure, boundPure]
  let valueSafe ← Term.exprToSyntax (← pureValueSafe operand ceiling.valuePure)
  let ceilingSafe ← Term.exprToSyntax (← pureValueSafe ceiling.bound boundPure)
  let valuePure ← Term.exprToSyntax ceiling.valuePure
  let bound ← Term.exprToSyntax ceiling.bound
  let boundPure ← Term.exprToSyntax boundPure
  let dominates ← Term.exprToSyntax dominates
  try commitWhen do
    evalTactic (← `(tactic| refine RePPL.Inference.Exact.Tools.ChurchBound.ofCeiling
      (valuePure := $valuePure) $valueSafe ?_ $bound
      (ceilingPure := $boundPure) $ceilingSafe ?_ $dominates))
    return true
  catch _ => return false

end Reading

end RePPL.Inference.Derive.Bracket.Likelihood

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
