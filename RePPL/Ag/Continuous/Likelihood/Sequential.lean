import Lean
import RePPL.Ag.Continuous.Likelihood.Reading
import Trust.Claim

/-! Mass of a sequential model from its likelihood bounds.

A model that interleaves draws and scores, `x ← p; score L₁; y ← q x; score
L₂; …`, has evidence `Z = ∫ p(dx) L₁(x) ∫ q(x, dy) L₂(x, y) ⋯`. When each
`Lᵢ` is positive and at most a ceiling `Bᵢ` that reads no draw, `0 < Z ≤ ∏ Bᵢ`.
The proof is monotonicity at each bind: the integral of a continuation whose
mass is at most `B` against a source of mass at most `A` is at most `A · B`,
and it is positive when the source charges something and the continuation is
positive everywhere.

`MassCeiling program ceiling` states both bounds for every interpretation of
`program` at every input. Its laws follow the program's constructors: a
probability has ceiling one, a positive score bounded by a ceiling has that
ceiling, and a bind multiplies its parts' ceilings when the continuation's
reads no draw (`MassCeiling.bind`). A ceiling found beneath binders `drawn`
is a function of the scope below them, read through `beneath drawn`, so the
bind law's side condition holds by the shape of the term.

`closeSequential` reads the program's bind chain at reducible transparency,
after the conditioning rule found no conditioning. Each score is a positive
call whose registered `CeilingFact` must read no draw at the call:
`CeilingFact.call_bound_beneath` lowers the ceiling through every binder
above the program's scope, as `CeilingFact.call_bound` does through one. The
walk is linear and stops at the first constructor it does not read.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Lean Meta Elab Tactic
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

variable {context : Ctx}

/-! ### Beneath binders -/

/-- A phrase moved beneath the binders `drawn`, newest first. -/
def weakenAll {judgment : Judgment} :
    (drawn : List Ty) → Phrase context judgment → Phrase (drawn ++ context) judgment
  | [], phrase => phrase
  | bound :: rest, phrase => (weakenAll rest phrase).weaken bound

/-- The environment below the binders `drawn`. -/
def dropAll : (drawn : List Ty) → Env base (drawn ++ context) → Env base context
  | [], input => input
  | _ :: rest, input => dropAll rest input.2

/-- A function of the scope below `drawn`, read beneath them. -/
def beneath {α : Type} (drawn : List Ty) (function : Env base context → α) :
    Env base (drawn ++ context) → α :=
  fun input => function (dropAll drawn input)

/-- Moving beneath binders keeps a phrase's purity. -/
@[trust_claim] theorem weakenAll_admitted {judgment : Judgment} (drawn : List Ty)
    (phrase : Phrase context judgment) :
    (weakenAll drawn phrase).admitted = phrase.admitted := by
  induction drawn with
  | nil => rfl
  | cons bound rest step =>
      exact (Phrase.admitted_rename (weakenAll rest phrase) (Renaming.weaken bound)).trans step

/-- A pure phrase moved beneath binders evaluates to itself below them. -/
@[trust_claim] theorem eval_weakenAll_pure {τ : Ty} (drawn : List Ty) {phrase : context ⊢ τ}
    (pure : Pure phrase) (weakenedPure : Pure (weakenAll drawn phrase))
    (input : Env base (drawn ++ context)) :
    (weakenAll drawn phrase).eval base weakenedPure input =
      phrase.eval base pure (dropAll drawn input) := by
  induction drawn with
  | nil => rfl
  | cons bound rest step =>
      have restPure : Pure (weakenAll rest phrase) := (weakenAll_admitted rest phrase).trans pure
      exact (eval_weaken_pure bound restPure weakenedPure input.1 input.2).trans
        (step restPure input.2)

/-- Moving beneath binders commutes with substitution. -/
@[trust_claim] theorem weakenAll_subst {Δ : Ctx} {judgment : Judgment} (drawn : List Ty)
    (phrase : Phrase Δ judgment) (substitution : Ch.Substitution Δ context) :
    weakenAll drawn (phrase.subst substitution) =
      phrase.subst (fun boundVar => weakenAll drawn (substitution boundVar)) := by
  induction drawn with
  | nil => rfl
  | cons bound rest step =>
      change (weakenAll rest (phrase.subst substitution)).rename (Renaming.weaken bound) = _
      rw [step, Phrase.rename_subst]
      rfl

/-! ### Ceilings beneath binders -/

/-- At a call beneath the binders `drawn`, a ceiling that unfolds to a peak
called at values of the scope below them is that call, moved beneath. -/
@[trust_claim] theorem CeilingFact.call_eq_beneath {Δ Δg : Ctx} {ceiling : Δ ⊢ ℝ>0} {peak : Δg ⊢ ℝ>0}
    {inner : Ch.Substitution Δg Δ} (unfolds : ceiling = peak.subst inner) (drawn : List Ty)
    (call : Ch.Substitution Δ (drawn ++ context)) (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar)) :
    ceiling.subst call = weakenAll drawn (peak.subst outer) := by
  rw [unfolds, Phrase.subst_comp, weakenAll_subst]
  congr 1
  funext τ boundVar
  exact reads boundVar

/-- The peak called at the values below the binders is pure, since the
ceiling is. -/
@[trust_claim] theorem CeilingFact.call_pure_beneath {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Ch.Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (drawn : List Ty)
    (call : Ch.Substitution Δ (drawn ++ context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar)) :
    Pure (peak.subst outer) := by
  have weakened := (fact.subst call callPure).ceiling_pure
  rw [CeilingFact.call_eq_beneath unfolds drawn call outer reads] at weakened
  exact (weakenAll_admitted drawn _).symm.trans weakened

/-- The call's value is at most the peak called at the values below the
binders. With `drawn = [ty]` this is `CeilingFact.call_bound`. -/
@[trust_claim] theorem CeilingFact.call_bound_beneath {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Ch.Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (drawn : List Ty)
    (call : Ch.Substitution Δ (drawn ++ context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar))
    (valuePure : Pure (value.subst call)) (boundPure : Pure (peak.subst outer))
    (input : Env base (drawn ++ context)) :
    le ((value.subst call).eval base valuePure input).val
      ((peak.subst outer).eval base boundPure (dropAll drawn input)).val := by
  have dominated := (fact.subst call callPure).dominates input
  have moved := CeilingFact.call_eq_beneath unfolds drawn call outer reads
  have weakenedPure : Pure (weakenAll drawn (peak.subst outer)) :=
    moved ▸ (fact.subst call callPure).ceiling_pure
  have read : (ceiling.subst call).eval base (fact.subst call callPure).ceiling_pure input =
      (weakenAll drawn (peak.subst outer)).eval base weakenedPure input :=
    congrFun (eval_congr moved _ _) input
  rw [read, eval_weakenAll_pure drawn boundPure weakenedPure input] at dominated
  exact dominated

/-- A call reads its arguments at the peak's parameters, beneath the binders,
where each argument does: the newest parameter, then the rest. -/
@[trust_claim] theorem reads_cons_beneath (drawn : List Ty) {Δg Δ : Ctx} {bound : Ty}
    {inner : Ch.Substitution Δg Δ} {outer : Ch.Substitution Δg context}
    {parameter : Val Δ bound} {value : Val context bound}
    (call : Ch.Substitution Δ (drawn ++ context))
    (head : parameter.subst call = weakenAll drawn value)
    (tail : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar)) :
    ∀ {τ : Ty} (boundVar : Var (bound :: Δg) τ),
      ((Ch.Substitution.comp (Ch.Substitution.lift inner) (Ch.Substitution.single parameter))
          boundVar).subst call =
        weakenAll drawn
          ((Ch.Substitution.comp (Ch.Substitution.lift outer) (Ch.Substitution.single value))
            boundVar)
  | _, .head => head
  | _, .tail boundVar =>
      (congrArg (fun entry => Phrase.subst entry call)
        (Ch.Substitution.call_tail inner parameter boundVar)).trans
        ((tail boundVar).trans (congrArg (weakenAll drawn)
          (Ch.Substitution.call_tail outer value boundVar)).symm)

/-- A peak with no parameters reads nothing. -/
@[trust_claim] theorem reads_nil_beneath (drawn : List Ty) {Δ : Ctx} (inner : Ch.Substitution [] Δ)
    (outer : Ch.Substitution [] context) (call : Ch.Substitution Δ (drawn ++ context)) :
    ∀ {τ : Ty} (boundVar : Var [] τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar) :=
  fun boundVar => nomatch boundVar

/-! ### Mass ceilings -/

/-- Every interpretation of `program` has, at every input, positive mass at
most `ceiling input`. -/
def MassCeiling {grade : Grade} {ty : Ty} (program : Code context grade ty)
    (ceiling : Env base context → NNReal) : Prop :=
  ∀ {environment : FirstOrderContext context} {result : FirstOrder ty}
    (model : Interpretation environment result program) (input : Env base context),
    ENNReal.lt ENNReal.zero (⟦model⟧ input Set.univ) ∧
      ENNReal.le (⟦model⟧ input Set.univ) (ENNReal.finite (ceiling input))

/-- Every interpretation of a bind is the bind of interpretations of its
parts. The graph is functional, so these may be any. -/
@[trust_claim] theorem bind_inversion {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    (model : Interpretation environment result (.bind source continuation)) :
    ∃ (firstType : FirstOrder first)
      (sourceModel : Interpretation environment firstType source)
      (continuationModel :
        Interpretation (FirstOrderContext.cons firstType environment) result continuation),
      ⟦model⟧ = ⟦sourceModel.bind continuationModel⟧ := by
  obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
    continuationDerivation, _⟩ := model.derivation
  exact ⟨firstType, ⟨sourceMeaning, sourceDerivation⟩,
    ⟨continuationMeaning, continuationDerivation⟩, Interpretation.unique model _⟩

/-- A probability has mass one. -/
@[trust_claim] theorem MassCeiling.probability {ty : Ty} (program : context ⊢ Prob ty) :
    MassCeiling program (fun _ => NNReal.one) := fun model input => by
  have total : ⟦model⟧ input Set.univ = ENNReal.one := (model.probability input).univ_eq_one
  rw [total]
  exact ⟨ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero, ENNReal.le_refl _⟩

/-- A positive score has its weight as its mass, so a ceiling on the weight is
one on the mass. -/
@[trust_claim] theorem MassCeiling.score (weight : context ⊢ ℝ≥0) (pure : Pure weight)
    (ceiling : Env base context → NNReal)
    (positive : ∀ input, NNReal.lt NNReal.zero (weight.eval base pure input))
    (bounded : ∀ input, NNReal.le (weight.eval base pure input) (ceiling input)) :
    MassCeiling (.score weight) ceiling := fun model input => by
  obtain ⟨_, measurable, kernel⟩ := model.derivation
  have mass : ⟦model⟧ input Set.univ = ENNReal.finite (weight.eval base pure input) := by
    change model.meaning.kernel input Set.univ = _
    rw [kernel, Meaning.score_apply weight measurable input,
      Measure.smul_apply_measurable _ _ (Space.univ _),
      (Measure.IsProbability.dirac _ ()).univ_eq_one, ENNReal.mul_one]
  rw [mass]
  exact ⟨positive input, bounded input⟩

/-- A bind's mass is the integral of the continuation's mass against the
source, so it is at most the product of their ceilings when the
continuation's reads no draw, and positive when both parts are. -/
@[trust_claim] theorem MassCeiling.bind {first ty : Ty} {left right : Grade}
    {source : Code context left first} {continuation : Code (first :: context) right ty}
    {sourceCeiling : Env base context → NNReal} (continuationCeiling : Env base context → NNReal)
    (sourceMass : MassCeiling source sourceCeiling)
    (continuationMass : MassCeiling continuation (fun pair => continuationCeiling pair.2)) :
    MassCeiling (.bind source continuation)
      (fun input => NNReal.mul (sourceCeiling input) (continuationCeiling input)) :=
  fun model input => by
  obtain ⟨firstType, sourceModel, continuationModel, same⟩ := bind_inversion model
  let reading := continuationModel.meaning.kernel.precomp (fun value => (value, input))
    (Space.pair_measurable (MeasurableMap.identity firstType.space)
      (MeasurableMap.constant firstType.space _ input))
  have mass : ⟦model⟧ input Set.univ =
      lintegral (⟦sourceModel⟧ input) (fun value => reading value Set.univ) := by
    rw [same]
    change (sourceModel.meaning.bind continuationModel.meaning).kernel input Set.univ = _
    rw [Meaning.bind_apply, Measure.bind_apply _ _ (Space.univ _)]
  obtain ⟨sourcePositive, sourceBounded⟩ := sourceMass sourceModel input
  rw [mass]
  refine ⟨lintegral_positive _ (region := Set.univ) sourcePositive
    (reading.measurable (Space.univ _))
    (fun value _ => (continuationMass continuationModel (value, input)).1), ?_⟩
  refine ENNReal.le_trans (lintegral_mono _
    (upper := fun _ => ENNReal.finite (continuationCeiling input))
    (fun value => (continuationMass continuationModel (value, input)).2)) ?_
  rw [lintegral_const, ENNReal.mul_comm, ← ENNReal.finite_mul_finite]
  exact ENNReal.mul_le_mul_right sourceBounded _

/-- Positive finite evidence at every input, from a mass ceiling. -/
@[trust_claim] theorem MassCeiling.normalizable {grade : Grade} {ty : Ty} {program : Code context grade ty}
    {ceiling : Env base context → NNReal} (mass : MassCeiling program ceiling)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (model : Interpretation environment result program) (input : Env base context) :
    Measure.IsNormalizable (⟦model⟧ input) := by
  obtain ⟨positive, bounded⟩ := mass model input
  exact { finite := ⟨ENNReal.finite_of_le bounded True.intro⟩
          nonzero := ENNReal.zero_lt_iff_ne_zero.mp positive }

/-- The same at a named program, through the equation of its definition. -/
@[trust_claim] theorem MassCeiling.normalizable_of_eq {grade : Grade} {ty : Ty}
    {program body : Code context grade ty} {ceiling : Env base context → NNReal}
    (same : program = body) (mass : MassCeiling body ceiling)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (model : Interpretation environment result program) (input : Env base context) :
    Measure.IsNormalizable (⟦model⟧ input) := by
  subst same
  exact mass.normalizable model input

/-! ### The laws as the reader applies them

Beneath the binders `drawn`, every ceiling is a function of the scope below
them, so each law below states its ceiling as `beneath drawn` of one. -/

/-- The ceiling a registered ceiling's peak gives, as a weight. -/
noncomputable def peakCeiling (bound : context ⊢ ℝ>0) (boundPure : Pure bound) :
    Env base context → NNReal :=
  fun input => base.positiveToNNReal (bound.eval base boundPure input)

/-- A probability beneath binders has ceiling one. -/
@[trust_claim] theorem MassCeiling.probability_beneath (drawn : List Ty) {ty : Ty}
    (program : (drawn ++ context) ⊢ Prob ty) :
    MassCeiling program (beneath drawn (fun _ : Env base context => NNReal.one)) :=
  MassCeiling.probability program

/-- A bind beneath binders multiplies its parts' ceilings. -/
@[trust_claim] theorem MassCeiling.bind_beneath (drawn : List Ty) {first ty : Ty} {left right : Grade}
    {source : Code (drawn ++ context) left first}
    {continuation : Code (first :: (drawn ++ context)) right ty}
    (sourceCeiling continuationCeiling : Env base context → NNReal)
    (sourceMass : MassCeiling source (beneath drawn sourceCeiling))
    (continuationMass : MassCeiling continuation (beneath (first :: drawn) continuationCeiling)) :
    MassCeiling (.bind source continuation)
      (beneath drawn (fun input => NNReal.mul (sourceCeiling input) (continuationCeiling input))) :=
  MassCeiling.bind (beneath drawn continuationCeiling) sourceMass continuationMass

/-- A score of a positive call beneath binders has the call's registered
ceiling, read at the scope below them. -/
@[trust_claim] theorem MassCeiling.call_beneath {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Ch.Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (drawn : List Ty)
    (call : Ch.Substitution Δ (drawn ++ context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = weakenAll drawn (outer boundVar))
    (valuePure : Pure (value.subst call)) (boundPure : Pure (peak.subst outer)) :
    MassCeiling (.score (.positiveToNNReal (value.subst call)))
      (beneath drawn (peakCeiling (peak.subst outer) boundPure)) :=
  MassCeiling.score (.positiveToNNReal (value.subst call)) valuePure
    (beneath drawn (peakCeiling (peak.subst outer) boundPure))
    (fun input => ((value.subst call).eval base valuePure input).property)
    (fun input => fact.call_bound_beneath unfolds drawn call callPure outer reads valuePure
      boundPure input)

namespace Reading

/-! ### Reading the chain -/

/-- One part of the chain, proved: `MassCeiling code (beneath drawn ceiling)`
with `ceiling` a function of the program's scope, and the scores it read. -/
structure ChainCeiling where
  proof : Expr
  ceiling : Expr
  scores : Nat

/-- What the walk found at one part of the chain. -/
inductive ChainOutcome where
  | proved (part : ChainCeiling)
  /-- A positive score whose ceiling the walk cannot read, for the reason the
  line gives. -/
  | refused (line : MessageData)
  /-- A constructor the walk does not read, or a weight that is not a
  positive value read as one. -/
  | absent

/-- The binders `drawn`, newest first, as a list term. -/
def drawnList (drawn : List Expr) : MetaM Expr :=
  mkListLit (mkConst ``Ch.Ty) drawn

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
    evalTactic (← `(tactic| simp only [RePPL.Ch.Phrase.subst, RePPL.Ch.Substitution.call_head,
      RePPL.Ch.Substitution.call_tail, RePPL.Ag.Continuous.weakenAll, RePPL.Ch.Phrase.weaken,
      RePPL.Ch.Phrase.rename, RePPL.Ch.Renaming.weaken]))
    let left ← getGoals
    setGoals saved
    unless left.isEmpty do return none
    return some (← mkExpectedTypeHint (← instantiateMVars proof) goalType)
  catch _ =>
    setGoals saved
    return none

/-- The score `positiveToNNReal value` beneath the binders `drawn`, proved
from the registered ceiling at `value`'s head read below them, or the one line
that says why not. `scopes` are the scopes below each binder, newest first,
ending at the program's scope `outerScope`. -/
def callBeneath (value : Expr) (drawn scopes : List Expr) (outerScope : Expr) :
    TacticM (Except MessageData ChainCeiling) := do
  let value := (← instantiateMVars value).consumeMData
  let (``Ch.Phrase.subst, #[_, _, function, _, call]) := value.getAppFnArgs
    | return .error m!"finds no bound on a score, which is not a call of a named Church \
        function"
  let some head ← termHead? function.consumeMData
    | return .error m!"finds no bound on a score, whose function has no name"
  let name := MessageData.ofConstName head
  let some entry := (summariesFor (← getEnv) .ceiling head)[0]?
    | return .error m!"finds no bound on a score: no `@[church]` ceiling is registered for \
        `{name}`"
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
  let drawnTerm ← drawnList drawn
  -- Each argument the peak reads, read below every binder.
  let mut outer ← mkAppOptM ``Ch.Surface.closedSubstitution #[some outerScope]
  let mut reads ← mkAppOptM ``reads_nil_beneath
    #[some outerScope, some drawnTerm, none, some innerBottom, some outer, some call]
  for (_, parameter) in innerLayers do
    let (``Ch.Phrase.var, #[_, bound, boundVar]) := (← whnfR parameter).getAppFnArgs
      | return .error m!"the ceiling of `{name}` calls its peak at an entry that is not a \
          parameter of `{name}`"
    let some index ← varIndex? boundVar
      | return .error m!"the ceiling of `{name}` reads a parameter it does not name"
    let some (_, argument) := callLayers[callLayers.size - 1 - index]?
      | return .error m!"the call of `{name}` has no argument at its parameter {index}"
    let some below ← lowerBeneath? scopes argument
      | return .error m!"the ceiling of `{name}` reads its argument {index}, which reads a \
          draw, so no bound holds at every draw"
    let some proof ← readsBeneath? (← mkEq (← mkAppM ``Ch.Phrase.subst #[parameter, call])
        (← mkAppOptM ``weakenAll #[some outerScope, none, some drawnTerm, some below]))
      | return .error m!"argument {index} of `{name}` is not read as its weakening"
    reads ← mkAppOptM ``reads_cons_beneath
      #[some outerScope, some drawnTerm, none, none, none, none, none, none, none, some call,
        some proof, some reads]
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
  let boundPure ← mkAppM ``CeilingFact.call_pure_beneath
    #[fact, unfolds, drawnTerm, call, callPure, outer, reads]
  let proof ← mkAppM ``MassCeiling.call_beneath
    #[fact, unfolds, drawnTerm, call, callPure, outer, reads, valuePure, boundPure]
  let ceiling ← mkAppM ``peakCeiling #[← mkAppM ``Ch.Phrase.subst #[peak, outer], boundPure]
  return .ok { proof, ceiling, scores := 1 }

/-- Read one part of the chain beneath the binders `drawn`. `scopes` are the
scopes below each binder, newest first, ending at the program's scope
`outerScope`. A probability is read whole; a bind and a score are read by
their parts; any other constructor stops the walk. -/
partial def walkChain (code : Expr) (drawn scopes : List Expr) (outerScope : Expr) :
    TacticM ChainOutcome := do
  let drawnTerm ← drawnList drawn
  let (``Ch.Phrase, #[_, judgment]) := (← whnfR (← inferType code)).getAppFnArgs
    | return .absent
  let (``Ch.Judgment.code, #[grade, _]) := (← whnfR judgment).getAppFnArgs | return .absent
  if (← whnfR grade).isConstOf ``Ch.Grade.prob then
    let proof ← mkAppOptM ``MassCeiling.probability_beneath
      #[some outerScope, some drawnTerm, none, some code]
    let ceiling ← withLocalDeclD `input (← mkAppM ``Ch.Env #[mkConst ``Ch.Semantics.base,
        outerScope]) fun input => do
      mkLambdaFVars #[input] (mkConst ``Problib.Real.NNReal.one)
    return .proved { proof, ceiling, scores := 0 }
  let reduced ← whnfR code
  match reduced.getAppFnArgs with
  | (``Ch.Phrase.bind, #[scope, first, _, _, _, source, continuation]) =>
      let .proved sourcePart ← walkChain source drawn scopes outerScope
        | return ← walkChain source drawn scopes outerScope
      let .proved continuationPart ←
          walkChain continuation (first :: drawn) (scope :: scopes) outerScope
        | return ← walkChain continuation (first :: drawn) (scope :: scopes) outerScope
      let proof ← mkAppOptM ``MassCeiling.bind_beneath
        #[some outerScope, some drawnTerm, none, none, none, none, none, none,
          some sourcePart.ceiling, some continuationPart.ceiling, some sourcePart.proof,
          some continuationPart.proof]
      let ceiling ← withLocalDeclD `input (← mkAppM ``Ch.Env #[mkConst ``Ch.Semantics.base,
          outerScope]) fun input => do
        mkLambdaFVars #[input] (← mkAppM ``Problib.Real.NNReal.mul
          #[(mkApp sourcePart.ceiling input).headBeta,
            (mkApp continuationPart.ceiling input).headBeta])
      return .proved { proof, ceiling, scores := sourcePart.scores + continuationPart.scores }
  | (``Ch.Phrase.score, #[_, weight]) =>
      -- Only a positive value read as a weight is read; any other weight
      -- stops the walk, as an unread constructor does.
      let some operand ← unaryOperand? ``Ch.UnaryOp.positiveToNNReal weight
        | return .absent
      match ← callBeneath operand drawn scopes outerScope with
      | .ok part => return .proved part
      | .error line => return .refused line
  | _ => return .absent

/-- Close `IsNormalizable (⟦i⟧ input)` for a bind chain of probabilities and
positive scores, through `MassCeiling.normalizable_of_eq`. The program is
read as written when it is a bind, or by its one unfolding. A chain with no
score is not this rule's. -/
def closeSequential (goal : MVarId) (program : Expr) : TacticM ConditionOutcome :=
  goal.withContext do
    let program := (← instantiateMVars program).consumeMData
    let (body, same) ← if (← whnfR program).isAppOf ``Ch.Phrase.bind then
        pure (program, ← mkEqRefl program)
      else
        let some found ← unfoldNamedOnce? program | return .absent
        pure found
    unless (← whnfR body).isAppOf ``Ch.Phrase.bind do
      return .absent
    let (``Ch.Phrase, #[outerScope, _]) := (← whnfR (← inferType program)).getAppFnArgs
      | return .absent
    let rule := MessageData.ofConstName ``MassCeiling.normalizable_of_eq
    let part ← match ← walkChain body [] [] outerScope with
      | .absent => return .absent
      | .refused line => return .refused m!"`{rule}` {line}"
      | .proved part => pure part
    if part.scores == 0 then
      return .absent
    let saved ← saveState
    try
      let closing ← mkConstWithFreshMVarLevels ``MassCeiling.normalizable_of_eq
      let (arguments, _, _) ← forallMetaTelescopeReducing (← inferType closing)
      for (index, proof) in [(6, same), (7, part.proof)] do
        unless ← isDefEq arguments[index]! proof do
          saved.restore
          return .refused m!"`{rule}` does not take the chain's ceiling"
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
      return .refused m!"`{rule}` does not apply to the chain"

end Reading

end RePPL.Ag.Continuous
