import RePPL.Ag.Continuous.Range
import RePPL.Ch.HigherOrder.DerivedRead
import RePPL.Ch.HigherOrder.Evidence
import Trust.Claim

/-! Mass from a conditioned likelihood.

A scored model `condition prior w` has positive finite evidence when the prior
is a probability and the likelihood `w` is bounded at each input and positive
at every draw: the bound caps the evidence at the bound, and positivity on a
set the prior charges makes the evidence positive. `condition_normalizable`
states this over every interpretation of the conditioning, and
`MassEvidence.ofCondition` gives the mass evidence the importance, SMC and PMMH
plans ask.

`derive` reads the two facts from the likelihood's shape. A constant is its
own bound. A positive value read as a weight, `positiveToNNReal v`, is positive
by its type, and a `CeilingFact` registered at `v`'s head bounds it: the value
is at most a ceiling at every environment. At a call the ceiling still reads
the call's arguments, and it bounds the weight only where it reads no draw.
`CeilingFact.call_bound` states when it reads none: the ceiling unfolds to a
peak called through the callee's parameters, and each argument the peak reads
is a value of the caller's scope weakened beneath the draw. The peak called at
those values is a term of the caller's scope, and read as a real it is the
`ChurchBound` that rejection asks (`ChurchBound.ofCeiling`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Substitution

/-- A call's substitution reads its newest argument at the newest parameter. -/
@[trust_claim] theorem call_head {source target : Ctx} {bound : Ty} (rest : Substitution source target)
    (argument : Val target bound) :
    comp (lift rest) (single argument) Var.head = argument :=
  rfl

/-- A call's substitution reads every older parameter through the rest of the
call. -/
@[trust_claim] theorem call_tail {source target : Ctx} {bound ty : Ty} (rest : Substitution source target)
    (argument : Val target bound) (boundVar : Var source ty) :
    comp (lift rest) (single argument) (Var.tail boundVar) = rest boundVar :=
  Phrase.subst_single_rename (rest boundVar) argument

end RePPL.Ch.Substitution

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Probability (NNRat)
open Ch Ch.Semantics

variable {context : Ctx} {ty : Ty}

/-- At every input some finite bound dominates the likelihood at every draw. -/
def LikelihoodBounded (likelihood : (context, ty) ⊢ ℝ≥0) (pure : Pure likelihood) : Prop :=
  ∀ input : Env base context, ∃ bound : NNReal, ∀ sampled : ty.denote base,
    NNReal.le (likelihood.eval base pure (sampled, input)) bound

/-- The likelihood is positive at every input and draw. -/
def LikelihoodPositive (likelihood : (context, ty) ⊢ ℝ≥0) (pure : Pure likelihood) : Prop :=
  ∀ (input : Env base context) (sampled : ty.denote base),
    NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input))

/-- Z > 0 from positivity on a region the prior charges at every input, and
Z < ∞ from the bound. -/
@[trust_claim] theorem condition_normalizable_on {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : HigherOrder.FirstOrderInterpretation environment result (Code.condition prior likelihood))
    (priorInterpretation : HigherOrder.FirstOrderInterpretation environment result prior)
    (pure : Pure likelihood) (bounded : LikelihoodBounded likelihood pure)
    (region : Env base context → Set (ty.denote base))
    (charged : ∀ input, ENNReal.lt ENNReal.zero (priorInterpretation.kernel input (region input)))
    (positive : ∀ input sampled, region input sampled →
      NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input)))
    (input : Env base context) :
    Measure.IsNormalizable (model.kernel input) := by
  obtain ⟨bound, dominated⟩ := bounded input
  rw [HigherOrder.FirstOrderInterpretation.kernel_condition_apply model priorInterpretation pure input]
  exact Measure.withDensity_isNormalizable_of_bounded
    (priorInterpretation.kernel_isProbability input).to_finite
    ((ValueMeasurable.weight (HigherOrder.valueMeasurable (FirstOrderContext.cons result environment)
        .nnreal likelihood pure)).comp
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space environment.space input)))
    (bound := ENNReal.finite bound) True.intro dominated (charged input) (positive input)

/-- Evidence that a conditioned likelihood leaves positive mass: at every
input, a region of the draws the prior charges, on which the likelihood is
positive. Positivity alone says nothing of the mass: a likelihood positive
only on a set the prior gives no mass leaves zero evidence. -/
structure ChargedRegion {environment : FirstOrderContext context} {result : FirstOrder ty}
    {prior : context ⊢ Prob ty}
    (priorInterpretation : HigherOrder.FirstOrderInterpretation environment result prior)
    (likelihood : (context, ty) ⊢ ℝ≥0) (pure : Pure likelihood) where
  region : Env base context → Set (ty.denote base)
  charged : ∀ input, ENNReal.lt ENNReal.zero (priorInterpretation.kernel input (region input))
  positive : ∀ input sampled, region input sampled →
    NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input))

/-- Z > 0 from a charged region and Z < ∞ from the bound. -/
@[trust_claim] theorem condition_normalizable_charged {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : HigherOrder.FirstOrderInterpretation environment result (Code.condition prior likelihood))
    {priorInterpretation : HigherOrder.FirstOrderInterpretation environment result prior}
    {pure : Pure likelihood} (bounded : LikelihoodBounded likelihood pure)
    (evidence : ChargedRegion priorInterpretation likelihood pure) (input : Env base context) :
    Measure.IsNormalizable (model.kernel input) :=
  condition_normalizable_on model priorInterpretation pure bounded evidence.region
    evidence.charged evidence.positive input

/-- Z < ∞ from the bound and Z > 0 from positivity at every draw, which the
prior charges because it is a probability. -/
@[trust_claim] theorem condition_normalizable {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : HigherOrder.FirstOrderInterpretation environment result (Code.condition prior likelihood))
    (pure : Pure likelihood) (bounded : LikelihoodBounded likelihood pure)
    (positive : LikelihoodPositive likelihood pure) (input : Env base context) :
    Measure.IsNormalizable (model.kernel input) := by
  let priorInterpretation : HigherOrder.FirstOrderInterpretation environment result prior :=
    ⟨model.interpretable.1⟩
  exact condition_normalizable_on model priorInterpretation pure bounded (fun _ => Set.univ)
    (fun input => by
      rw [(priorInterpretation.kernel_isProbability input).univ_eq_one]
      exact ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero)
    (fun input sampled _ => positive input sampled) input

/-- The same at a named program, through the equation of its definition. -/
@[trust_claim] theorem condition_normalizable_of_eq {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : context ⊢ Measure ty} {prior : context ⊢ Prob ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} (same : program = Code.condition prior likelihood)
    (model : Interpretation environment result program)
    (pure : Pure likelihood) (bounded : LikelihoodBounded likelihood pure)
    (positive : LikelihoodPositive likelihood pure) (input : Env base context) :
    Measure.IsNormalizable (⟦model⟧ input) := by
  subst same
  have normalizable := condition_normalizable
    (HigherOrder.FirstOrderInterpretation.ofInterpretation model) pure bounded positive input
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at normalizable
  exact normalizable

/-- The same at a named program's law kernel, through the equation of its
definition. -/
@[trust_claim] theorem condition_lawNormalizable_of_eq {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : context ⊢ Measure ty} {prior : context ⊢ Prob ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} (same : program = Code.condition prior likelihood)
    (model : HigherOrder.FirstOrderInterpretation environment result program)
    (pure : Pure likelihood) (bounded : LikelihoodBounded likelihood pure)
    (positive : LikelihoodPositive likelihood pure) (input : Env base context) :
    Measure.IsNormalizable (model.kernel input) := by
  subst same
  exact condition_normalizable model pure bounded positive input

/-- Z > 0 from a charged region and Z < ∞ from the bound, at a named
program's law kernel. The region is read at any interpretation of the prior:
all of them are one proof. -/
@[trust_claim] theorem condition_lawNormalizable_charged_of_eq
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : context ⊢ Measure ty} {prior : context ⊢ Prob ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} (same : program = Code.condition prior likelihood)
    (model : HigherOrder.FirstOrderInterpretation environment result program)
    (pure : Pure likelihood) (bounded : LikelihoodBounded likelihood pure)
    (evidence :
      ∀ priorInterpretation : HigherOrder.FirstOrderInterpretation environment result prior,
        ChargedRegion priorInterpretation likelihood pure)
    (input : Env base context) :
    Measure.IsNormalizable (model.kernel input) := by
  subst same
  exact condition_normalizable_charged model bounded (evidence ⟨model.interpretable.1⟩) input

/-- The mass evidence the importance, SMC and PMMH plans ask, at every encoded
parameter. -/
@[trust_claim] noncomputable def MassEvidence.ofCondition {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : Interpretation environment result (Code.condition prior likelihood))
    {α : Type} {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (pure : Pure likelihood) (bounded : LikelihoodBounded likelihood pure)
    (positive : LikelihoodPositive likelihood pure) :
    MassEvidence (⟦model⟧.precomp encode measurable) :=
  MassEvidence.ofNormalizablePrecomp model model encode measurable
    (condition_normalizable_of_eq rfl model pure bounded positive)

/-! ### Facts at likelihood shapes -/

/-- A constant weight is its own bound. -/
@[trust_claim] theorem LikelihoodBounded.nnrat (weight : NNRat) :
    LikelihoodBounded (context := context) (ty := ty) (.nnrat weight) rfl :=
  fun _ => ⟨base.nnrealLiteral weight, fun _ => le_refl _⟩

/-- A constant weight is positive where it is nonzero. -/
@[trust_claim] theorem LikelihoodPositive.nnrat (weight : NNRat) (nonzero : weight ≠ 0) :
    LikelihoodPositive (context := context) (ty := ty) (.nnrat weight) rfl := fun _ _ => by
  have positive : ENNReal.lt ENNReal.zero weight.toENNReal :=
    ENNReal.zero_lt_iff_ne_zero.mpr fun equal =>
      nonzero ((Problib.Probability.NNRat.toENNReal_eq_zero_iff weight).mp equal)
  exact positive

/-- A positive real read as a weight is positive by its type. -/
@[trust_claim] theorem LikelihoodPositive.positiveToNNReal {value : (context, ty) ⊢ ℝ>0} (pure : Pure value) :
    LikelihoodPositive (.positiveToNNReal value) pure :=
  fun input sampled => (value.eval base pure (sampled, input)).property

/-- A nonnegative likelihood read as a real and clamped back keeps its bound. -/
@[trust_claim] theorem LikelihoodBounded.clamped {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (bounded : LikelihoodBounded likelihood pure) :
    LikelihoodBounded (.toNNReal (.nnrealToReal likelihood)) pure := fun input => by
  obtain ⟨bound, dominated⟩ := bounded input
  refine ⟨bound, fun sampled => ?_⟩
  rw [toNNReal_nnrealToReal_eval likelihood pure (sampled, input)]
  exact dominated sampled

/-- A positive likelihood read as a real and clamped back stays positive. -/
@[trust_claim] theorem LikelihoodPositive.clamped {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (positive : LikelihoodPositive likelihood pure) :
    LikelihoodPositive (.toNNReal (.nnrealToReal likelihood)) pure := fun input sampled => by
  rw [toNNReal_nnrealToReal_eval likelihood pure (sampled, input)]
  exact positive input sampled

/-- A likelihood whose range tops out at `high` is bounded by it. -/
@[trust_claim] theorem LikelihoodBounded.ofRange {likelihood : (context, ty) ⊢ ℝ≥0} (pure : Pure likelihood)
    {range : Range} (known : rangeOf likelihood (Box.unknown _) = some range) :
    LikelihoodBounded likelihood pure := fun input =>
  ⟨NNReal.ofReal (selection.ofRat range.high), fun sampled => by
    have holds : range.Holds (NNReal.toReal (likelihood.eval base pure (sampled, input))) :=
      rangeOf_sound likelihood pure (Box.unknown _) (sampled, input)
        (Box.unknown_holds _ _) range known
    change le (NNReal.toReal _) (NNReal.toReal (NNReal.ofReal _))
    rw [NNReal.toReal_ofReal
      (le_trans (likelihood.eval base pure (sampled, input)).property holds.2)]
    exact holds.2⟩

/-! ### Ceilings -/

/-- `value` is at most `ceiling` at every environment. Both purities are
proved once, where the fact is registered, so no use of the fact reduces the
constructor's body to check them. Registered under `@[church]`, it is keyed by
`value`'s head. -/
structure CeilingFact {Γ : Ctx} (value ceiling : Γ ⊢ ℝ>0) : Prop where
  value_pure : Pure value
  ceiling_pure : Pure ceiling
  dominates : ∀ environment : Env base Γ,
    le (value.eval base value_pure environment).val (ceiling.eval base ceiling_pure environment).val

/-- A ceiling moves through a call's substitution, whose entries are pure: one
fact per constructor serves every call of it. -/
@[trust_claim] theorem CeilingFact.subst {Δ Γ : Ctx} {value ceiling : Δ ⊢ ℝ>0} (fact : CeilingFact value ceiling)
    (substitution : Ch.Substitution Δ Γ)
    (substitutionPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (substitution boundVar)) :
    CeilingFact (value.subst substitution) (ceiling.subst substitution) where
  value_pure := subst_pure fact.value_pure substitution substitutionPure
  ceiling_pure := subst_pure fact.ceiling_pure substitution substitutionPure
  dominates environment := by
    rw [eval_subst_pure fact.value_pure substitution substitutionPure,
      eval_subst_pure fact.ceiling_pure substitution substitutionPure]
    exact fact.dominates _

/-- Equal pure phrases evaluate alike, whatever their purity proofs. -/
@[trust_claim] theorem eval_congr {Γ : Ctx} {τ : Ty} {left right : Γ ⊢ τ} (same : left = right)
    (leftPure : Pure left) (rightPure : Pure right) :
    left.eval base leftPure = right.eval base rightPure := by
  subst same
  rfl

/-- A pure phrase weakened beneath one binder evaluates to itself below it. -/
@[trust_claim] theorem eval_weaken_pure {Γ : Ctx} {τ : Ty} (bound : Ty) {phrase : Γ ⊢ τ} (pure : Pure phrase)
    (weakenedPure : Pure (phrase.weaken bound)) (value : bound.denote base) (input : Env base Γ) :
    (phrase.weaken bound).eval base weakenedPure (value, input) = phrase.eval base pure input := by
  have renamed := congrFun (Phrase.eval_rename base phrase (Renaming.weaken bound) weakenedPure)
    (value, input)
  simp only [JDen.comap, Renaming.eval_weaken] at renamed
  exact renamed

/-- At a call, a ceiling reads no draw when it unfolds to a peak called
through the callee's parameters, and each argument the peak reads is a value
of the caller's scope weakened beneath the draw. The ceiling at the call is
then the peak called at those values, a term of the caller's scope, weakened.
Every step is a substitution law. -/
@[trust_claim] theorem CeilingFact.call_eq {Δ Δg : Ctx} {ceiling : Δ ⊢ ℝ>0} {peak : Δg ⊢ ℝ>0}
    {inner : Ch.Substitution Δg Δ} (unfolds : ceiling = peak.subst inner)
    (call : Ch.Substitution Δ (ty :: context)) (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty) :
    ceiling.subst call = (peak.subst outer).weaken ty := by
  rw [unfolds, Phrase.subst_comp, Phrase.weaken, Phrase.rename_subst]
  congr 1
  funext τ boundVar
  exact reads boundVar

/-- The peak called at the caller's values is pure, since the ceiling is. -/
@[trust_claim] theorem CeilingFact.call_pure {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Ch.Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (call : Ch.Substitution Δ (ty :: context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty) :
    Pure (peak.subst outer) := by
  have weakened := (fact.subst call callPure).ceiling_pure
  rw [CeilingFact.call_eq unfolds call outer reads, Phrase.weaken] at weakened
  exact (Phrase.admitted_rename (peak.subst outer) (Renaming.weaken ty)).symm.trans weakened

/-- The call's value is at most the peak called at the caller's values. -/
@[trust_claim] theorem CeilingFact.call_bound {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Ch.Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (call : Ch.Substitution Δ (ty :: context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty)
    (valuePure : Pure (value.subst call)) (boundPure : Pure (peak.subst outer))
    (input : Env base context) (sampled : ty.denote base) :
    le ((value.subst call).eval base valuePure (sampled, input)).val
      ((peak.subst outer).eval base boundPure input).val := by
  have dominated := (fact.subst call callPure).dominates (sampled, input)
  have moved := CeilingFact.call_eq unfolds call outer reads
  have weakenedPure : Pure ((peak.subst outer).weaken ty) :=
    moved ▸ (fact.subst call callPure).ceiling_pure
  have read : (ceiling.subst call).eval base (fact.subst call callPure).ceiling_pure
      (sampled, input) = ((peak.subst outer).weaken ty).eval base weakenedPure (sampled, input) :=
    congrFun (eval_congr moved _ _) (sampled, input)
  rw [read, eval_weaken_pure ty boundPure weakenedPure sampled input] at dominated
  exact dominated

/-- A ceiling that reads no draw at a call bounds the call's weight at every
input. -/
@[trust_claim] theorem LikelihoodBounded.ofCallCeiling {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Ch.Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (call : Ch.Substitution Δ (ty :: context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Ch.Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty)
    (valuePure : Pure (value.subst call)) :
    LikelihoodBounded (.positiveToNNReal (value.subst call)) valuePure := fun input =>
  let boundPure := fact.call_pure unfolds call callPure outer reads
  ⟨base.positiveToNNReal ((peak.subst outer).eval base boundPure input), fun sampled =>
    fact.call_bound unfolds call callPure outer reads valuePure boundPure input sampled⟩

/-- Rejection's bound for a positive likelihood read through the clamp,
`nnrealToReal (positiveToNNReal value)`, from a ceiling of the caller's scope.
The bound is `positiveToReal ceiling`, a real Church term. -/
@[trust_claim] noncomputable def ChurchBound.ofCeiling {environment : FirstOrderContext context}
    {result : FirstOrder ty} {value : (context, ty) ⊢ ℝ>0} {valuePure : Pure value}
    (valueMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .positive value valuePure)
    (ceiling : context ⊢ ℝ>0) {ceilingPure : Pure ceiling}
    (ceilingMeasurable : ValueMeasurable environment .positive ceiling ceilingPure)
    (dominates : ∀ input sampled,
      le (value.eval base valuePure (sampled, input)).val
        (ceiling.eval base ceilingPure input).val) :
    ChurchBound environment result (.nnrealToReal (.positiveToNNReal value)) where
  weight_pure := valuePure
  weight_measurable :=
    ValueMeasurable.nnrealToReal (ValueMeasurable.positiveToNNReal valueMeasurable)
  bound := .positiveToReal ceiling
  bound_pure := ceilingPure
  bound_measurable := ValueMeasurable.positiveToReal ceilingMeasurable
  positive input := (ceiling.eval base ceilingPure input).property
  dominates input sampled := dominates input sampled

end RePPL.Ag.Continuous
