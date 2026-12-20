module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Range
public import RePPL.Ch.Meaning.Reading.DerivedRead
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import Probability.Measure.Integral.Density.Finite
meta import Trust.Claim

@[expose] public section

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
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Binding.Substitution.call_head
    {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (rest : Syntax.Binding.Substitution source target) (argument : Syntax.Core.Val target bound) :
    Syntax.Binding.Substitution.comp (Syntax.Binding.Substitution.lift rest)
        (Syntax.Binding.Substitution.single argument) Syntax.Core.Var.head = argument :=
  rfl

/-- A call's substitution reads every older parameter through the rest of the
call. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Binding.Substitution.call_tail
    {source target : Syntax.Core.Ctx} {bound ty : Syntax.Type.Ty}
    (rest : Syntax.Binding.Substitution source target) (argument : Syntax.Core.Val target bound)
    (boundVar : Syntax.Core.Var source ty) :
    Syntax.Binding.Substitution.comp (Syntax.Binding.Substitution.lift rest)
        (Syntax.Binding.Substitution.single argument) (Syntax.Core.Var.tail boundVar) =
      rest boundVar :=
  Syntax.Core.Phrase.subst_single_rename (rest boundVar) argument

end RePPL.Ch.Substitution

namespace RePPL.Inference.Density.Likelihood

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Discrete (NNRat)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Uniform Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.Meaning (meaning)

variable {context : Ctx} {ty : Ty}

/-- At every input some finite bound dominates the likelihood at every draw. -/
def LikelihoodBounded (likelihood : (context, ty) ⊢ ℝ≥0)
    (safe : Meaning.Safe likelihood Probability.Measure.Set.univ) : Prop :=
  ∀ input : (Types.environment context).Carrier,
    ∃ bound : NNReal,
      ∀ sampled : (Types.space ty).Carrier,
        NNReal.le (meaning likelihood safe (sampled, input)) bound

/-- The likelihood is positive at every input and draw. -/
def LikelihoodPositive (likelihood : (context, ty) ⊢ ℝ≥0)
    (safe : Meaning.Safe likelihood Probability.Measure.Set.univ) : Prop :=
  ∀ (input : (Types.environment context).Carrier) (sampled : (Types.space ty).Carrier),
    NNReal.lt NNReal.zero (meaning likelihood safe (sampled, input))

/-- The semantic bound specializes to the original first-order observations. -/
@[trust_claim] theorem LikelihoodBounded.atAtomic {likelihood : (context, ty) ⊢ ℝ≥0}
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe) (pure : Pure likelihood)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (input : Env base context) :
    ∃ bound : NNReal,
      ∀ sampled : ty.denote base, NNReal.le (likelihood.eval base pure (sampled, input)) bound := by
  obtain ⟨bound, dominates⟩ := bounded (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)
  refine ⟨bound, fun sampled => ?_⟩
  have observed := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (FirstOrderContext.cons result environment) (.real .nonneg) likelihood pure safe
    (sampled, input)
  exact observed ▸ dominates (Comparison.ofAtomic result sampled)

/-- Every original first-order pointwise bound gives the semantic certificate. -/
@[trust_claim] theorem LikelihoodBounded.ofAtomic {likelihood : (context, ty) ⊢ ℝ≥0}
    (pure : Pure likelihood) (safe : Meaning.Safe likelihood Probability.Measure.Set.univ)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (bounded : ∀ input : Env base context,
      ∃ bound : NNReal,
        ∀ sampled : ty.denote base, NNReal.le (likelihood.eval base pure (sampled, input)) bound) :
    LikelihoodBounded likelihood safe := by
  intro input
  obtain ⟨bound, dominates⟩ := bounded (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
  refine ⟨bound, fun sampled => ?_⟩
  have observed := Meaning.Safe.FirstOrder.toAtomic_meaning
    (FirstOrderContext.cons result environment) (.real .nonneg) likelihood pure safe
    (sampled, input)
  exact observed.symm ▸ dominates (Comparison.toAtomic result sampled)

/-- Positivity specializes through the same canonical carrier maps. -/
@[trust_claim] theorem LikelihoodPositive.atAtomic {likelihood : (context, ty) ⊢ ℝ≥0}
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (positive : LikelihoodPositive likelihood safe) (pure : Pure likelihood)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (input : Env base context)
    (sampled : ty.denote base) :
    NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input)) := by
  have observed := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (FirstOrderContext.cons result environment) (.real .nonneg) likelihood pure safe
    (sampled, input)
  exact observed ▸ positive (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)
    (Comparison.ofAtomic result sampled)

/-- Original first-order positivity covers all semantic inputs. -/
@[trust_claim] theorem LikelihoodPositive.ofAtomic {likelihood : (context, ty) ⊢ ℝ≥0}
    (pure : Pure likelihood) (safe : Meaning.Safe likelihood Probability.Measure.Set.univ)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (positive : ∀ (input : Env base context) (sampled : ty.denote base),
      NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input))) :
    LikelihoodPositive likelihood safe := by
  intro input sampled
  have observed := Meaning.Safe.FirstOrder.toAtomic_meaning
    (FirstOrderContext.cons result environment) (.real .nonneg) likelihood pure safe
    (sampled, input)
  exact observed.symm ▸ positive (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)
    (Comparison.toAtomic result sampled)

/-- The conditioned body, a score of the likelihood returning the draw. -/
abbrev ConditionBody {environment : FirstOrderContext context} (result : FirstOrder ty)
    (likelihood : (context, ty) ⊢ ℝ≥0) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation (FirstOrderContext.cons result environment)
    result (.bind (.score likelihood) (.ret (.var (.tail .head))) : Code (ty :: context) .sfin ty)

/-- Z > 0 from positivity on a region the prior charges at every input, and
Z < ∞ from the bound. -/
@[trust_claim] theorem condition_normalizable_on {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Code.condition prior likelihood))
    (priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior)
    (body : ConditionBody (environment := environment) result likelihood) (pure : Pure likelihood)
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe) (region : Env base context → Set (ty.denote base))
    (charged : ∀ input, ENNReal.lt ENNReal.zero (priorInterpretation.kernel input (region input)))
    (positive : ∀ input sampled,
      region input sampled → NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input)))
    (input : Env base context) : Measure.IsNormalizable (model.kernel input) := by
  obtain ⟨bound, dominated⟩ := bounded.atAtomic pure environment result input
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_condition_apply model
      priorInterpretation body pure input]
  exact Measure.withDensity_isNormalizable_of_bounded
    (priorInterpretation.kernel_isProbability input).to_finite
    ((ValueMeasurable.weight (Meaning.Measurable.Evidence.valueMeasurable
        (FirstOrderContext.cons result environment) (.real .nonneg) likelihood pure)).comp
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space environment.space input)))
    (bound := ENNReal.finite bound) True.intro dominated (charged input) (positive input)

/-- Evidence that a conditioned likelihood leaves positive mass: at every
input, a region of the draws the prior charges, on which the likelihood is
positive. -/
structure ChargedRegion {environment : FirstOrderContext context} {result : FirstOrder ty}
    {prior : context ⊢ Prob ty}
    (priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior)
    (likelihood : (context, ty) ⊢ ℝ≥0) (pure : Pure likelihood) where
  region : Env base context → Set (ty.denote base)
  charged : ∀ input, ENNReal.lt ENNReal.zero (priorInterpretation.kernel input (region input))
  positive : ∀ input sampled, region input sampled →
    NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input))

/-- Z > 0 from a charged region and Z < ∞ from the bound. -/
@[trust_claim] theorem condition_normalizable_charged {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Code.condition prior likelihood))
    {priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior}
    (body : ConditionBody (environment := environment) result likelihood) {pure : Pure likelihood}
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe)
    (evidence : ChargedRegion priorInterpretation likelihood pure) (input : Env base context) :
    Measure.IsNormalizable (model.kernel input) :=
  condition_normalizable_on model priorInterpretation body pure bounded evidence.region
    evidence.charged evidence.positive input

/-- Z < ∞ from the bound and Z > 0 from positivity at every draw, which the
prior charges because it is a probability. -/
@[trust_claim] theorem condition_normalizable {environment : FirstOrderContext context}
    {result : FirstOrder ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Code.condition prior likelihood))
    (body : ConditionBody (environment := environment) result likelihood) (pure : Pure likelihood)
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe) (positive : LikelihoodPositive likelihood safe)
    (input : Env base context) : Measure.IsNormalizable (model.kernel input) := by
  let priorInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      prior := model.source
  exact condition_normalizable_on model priorInterpretation body pure bounded (fun _ => Set.univ)
    (fun input => by
      rw [(priorInterpretation.kernel_isProbability input).univ_eq_one]
      exact ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero)
    (fun input sampled _ => positive.atAtomic pure environment result input sampled) input

/-- The same at a named program's law kernel, through the equation of its
definition. -/
@[trust_claim] theorem condition_lawNormalizable_of_eq {environment : FirstOrderContext context}
    {result : FirstOrder ty} {program : context ⊢ Measure ty} {prior : context ⊢ Prob ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} (same : program = Code.condition prior likelihood)
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (body : ConditionBody (environment := environment) result likelihood) (pure : Pure likelihood)
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe) (positive : LikelihoodPositive likelihood safe)
    (input : Env base context) : Measure.IsNormalizable (model.kernel input) := by
  subst same
  exact condition_normalizable model body pure bounded positive input

/-- Z > 0 from a charged region and Z < ∞ from the bound, at a named
program's law kernel. The region is read at any interpretation of the prior. -/
@[trust_claim] theorem condition_lawNormalizable_charged_of_eq
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : context ⊢ Measure ty} {prior : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0}
    (same : program = Code.condition prior likelihood)
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (body : ConditionBody (environment := environment) result likelihood) (pure : Pure likelihood)
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe)
    (evidence : ∀ priorInterpretation :
        Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior,
      ChargedRegion priorInterpretation likelihood pure)
    (input : Env base context) : Measure.IsNormalizable (model.kernel input) := by
  subst same
  exact condition_normalizable_charged model body bounded (evidence model.source) input

/-- The mass evidence the importance, SMC and PMMH plans ask, at every encoded
parameter. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Weighting.MassEvidence.ofCondition
    {environment : FirstOrderContext context} {result : FirstOrder ty} {prior : context ⊢ Prob ty}
    {likelihood : (context, ty) ⊢ ℝ≥0}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Code.condition prior likelihood))
    (body : ConditionBody (environment := environment) result likelihood) {α : Type}
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (pure : Pure likelihood)
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe) (positive : LikelihoodPositive likelihood safe) :
    Exact.Weighting.MassEvidence (model.kernel.precomp encode measurable) :=
  Exact.Weighting.MassEvidence.ofNormalizable _ fun input => by
    rw [Kernel.precomp_apply]
    exact condition_normalizable model body pure bounded positive (encode input)

/-! ### Facts at likelihood shapes -/

/-- A constant weight is its own bound. -/
@[trust_claim] theorem LikelihoodBounded.nnrat (weight : NNRat)
    (safe : Meaning.Safe
      (.rat .nonneg ⟨weight.val, decide_eq_true weight.nonnegative⟩ : (context, ty) ⊢ ℝ≥0)
      Probability.Measure.Set.univ) :
    LikelihoodBounded (.rat .nonneg ⟨weight.val, decide_eq_true weight.nonnegative⟩) safe :=
  fun _ =>
    ⟨Values.literalPoint (place := .top) (.real .nonneg)
        (⟨weight.val, decide_eq_true weight.nonnegative⟩ : RatIn .nonneg),
      fun _ =>
        (Meaning.Safe.Rules.literal_apply (.real .nonneg) ⟨weight.val, decide_eq_true weight.nonnegative⟩ safe _).symm ▸ Construction.Dedekind.le_refl _⟩

/-- A constant weight is positive where it is nonzero. -/
@[trust_claim] theorem LikelihoodPositive.nnrat (weight : NNRat) (nonzero : weight ≠ 0)
    (safe : Meaning.Safe
      (.rat .nonneg ⟨weight.val, decide_eq_true weight.nonnegative⟩ : (context, ty) ⊢ ℝ≥0)
      Probability.Measure.Set.univ) :
    LikelihoodPositive (.rat .nonneg ⟨weight.val, decide_eq_true weight.nonnegative⟩) safe :=
  fun _ _ => by
    have positive : ENNReal.lt ENNReal.zero weight.toENNReal :=
      ENNReal.zero_lt_iff_ne_zero.mpr fun equal =>
        nonzero ((Probability.Discrete.NNRat.toENNReal_eq_zero_iff weight).mp equal)
    exact (Meaning.Safe.Rules.literal_apply (.real .nonneg) ⟨weight.val, decide_eq_true weight.nonnegative⟩ safe _).symm ▸ positive

/-- A positive read as a weight means its operand's meaning read as one. -/
@[trust_claim] theorem meaning_positiveToNNReal {Γ : Ctx} (value : Γ ⊢ ℝ>0)
    (safe : Meaning.Safe (.widen (e := .nonneg) rfl value : Γ ⊢ ℝ≥0) Probability.Measure.Set.univ)
    (valueSafe : Meaning.Safe value Probability.Measure.Set.univ)
    (point : (Types.environment Γ).Carrier) :
    meaning (.widen (e := .nonneg) rfl value : Γ ⊢ ℝ≥0) safe point =
      (⟨(meaning value valueSafe point).val, (meaning value valueSafe point).property.left⟩ : NNReal) :=
  Meaning.Safe.Values.unary_apply _ value safe valueSafe point

/-- A positive real read as a weight is positive by its type. -/
@[trust_claim] theorem LikelihoodPositive.positiveToNNReal {value : (context, ty) ⊢ ℝ>0}
    (valueSafe : Meaning.Safe value Probability.Measure.Set.univ)
    (safe : Meaning.Safe (.widen (e := .nonneg) rfl value : (context, ty) ⊢ ℝ≥0)
      Probability.Measure.Set.univ) : LikelihoodPositive (.widen (e := .nonneg) rfl value) safe :=
  fun input sampled => by
    rw [meaning_positiveToNNReal value safe valueSafe]
    exact (meaning value valueSafe (sampled, input)).property

/-- A clamped real reading of a weight means the weight. -/
@[trust_claim] theorem meaning_clamped {likelihood : (context, ty) ⊢ ℝ≥0}
    (safe : Meaning.Safe likelihood Probability.Measure.Set.univ)
    (clampedSafe : Meaning.Safe (.clamp (.widen (e := .all) rfl likelihood) : (context, ty) ⊢ ℝ≥0)
      Probability.Measure.Set.univ)
    (point : (Types.environment (ty :: context)).Carrier) :
    meaning (.clamp (.widen (e := .all) rfl likelihood) : (context, ty) ⊢ ℝ≥0) clampedSafe point =
      meaning likelihood safe point := by
  rw [Meaning.Safe.Values.unary_apply _ _ clampedSafe (Meaning.Safe.unary _ safe),
    Meaning.Safe.Values.unary_apply _ _ _ safe]
  change (⟨base.clamp (meaning likelihood safe point).val, base.clamp_mem _⟩ : NNReal) = _
  exact toNNReal_nnrealToReal _

/-- A nonnegative likelihood read as a real and clamped back keeps its bound. -/
@[trust_claim] theorem LikelihoodBounded.clamped {likelihood : (context, ty) ⊢ ℝ≥0}
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (bounded : LikelihoodBounded likelihood safe)
    (clampedSafe : Meaning.Safe (.clamp (.widen (e := .all) rfl likelihood) : (context, ty) ⊢ ℝ≥0)
      Probability.Measure.Set.univ) :
    LikelihoodBounded (.clamp (.widen (e := .all) rfl likelihood)) clampedSafe := fun input => by
  obtain ⟨bound, dominated⟩ := bounded input
  refine ⟨bound, fun sampled => ?_⟩
  rw [meaning_clamped safe clampedSafe]
  exact dominated sampled

/-- A positive likelihood read as a real and clamped back stays positive. -/
@[trust_claim] theorem LikelihoodPositive.clamped {likelihood : (context, ty) ⊢ ℝ≥0}
    {safe : Meaning.Safe likelihood Probability.Measure.Set.univ}
    (positive : LikelihoodPositive likelihood safe)
    (clampedSafe : Meaning.Safe (.clamp (.widen (e := .all) rfl likelihood) : (context, ty) ⊢ ℝ≥0)
      Probability.Measure.Set.univ) :
    LikelihoodPositive (.clamp (.widen (e := .all) rfl likelihood)) clampedSafe :=
  fun input sampled => by
    rw [meaning_clamped safe clampedSafe]
    exact positive input sampled

/-- A likelihood whose range tops out at `high` is bounded by it. -/
@[trust_claim] theorem LikelihoodBounded.ofRange {likelihood : (context, ty) ⊢ ℝ≥0}
    (pure : Pure likelihood) {range : Range.Interval.Range}
    (known : Range.Interval.rangeOf likelihood (Range.Interval.Box.unknown _) = some range) :
    LikelihoodBounded likelihood (Meaning.Safe.of_pure pure (region := _)) :=
  fun input =>
    ⟨NNReal.ofReal (selection.ofRat range.high), fun sampled => by
      have safe : Meaning.Safe likelihood Probability.Measure.Set.univ :=
        Meaning.Safe.of_pure pure (region := _)
      have holds : range.Holds (NNReal.toReal (meaning likelihood safe (sampled, input))) :=
        Range.Interval.rangeOf_law_sound likelihood safe (Range.Interval.Box.unknown _)
          (sampled, input) (Range.Interval.Box.unknown_lawHolds _ _) range known
      change le (NNReal.toReal _) (NNReal.toReal (NNReal.ofReal _))
      rw [NNReal.toReal_ofReal (Construction.Dedekind.le_trans
        (meaning likelihood safe (sampled, input)).property holds.2)]
      exact holds.2⟩

/-! ### Ceilings -/

/-- `value` is at most `ceiling` at every environment, read through their
global meanings. The purities serve the raw evaluations the plans read, and the
safeties the meanings. -/
structure CeilingFact {Γ : Ctx} (value ceiling : Γ ⊢ ℝ>0) : Prop where
  value_pure : Pure value
  ceiling_pure : Pure ceiling
  value_safe : Meaning.Safe value Probability.Measure.Set.univ
  ceiling_safe : Meaning.Safe ceiling Probability.Measure.Set.univ
  dominates : ∀ input : (Types.environment Γ).Carrier,
    le (meaning value value_safe input).val (meaning ceiling ceiling_safe input).val

/-- Exact coverage of the original first-order ceiling premise. -/
@[trust_claim] theorem CeilingFact.ofAtomic {Γ : Ctx} (environment : FirstOrderContext Γ)
    {value ceiling : Γ ⊢ ℝ>0} (valuePure : Pure value) (ceilingPure : Pure ceiling)
    (valueSafe : Meaning.Safe value Probability.Measure.Set.univ)
    (ceilingSafe : Meaning.Safe ceiling Probability.Measure.Set.univ)
    (bound : ∀ input : Env base Γ,
      le (value.eval base valuePure input).val (ceiling.eval base ceilingPure input).val) :
    CeilingFact value ceiling where
  value_pure := valuePure
  ceiling_pure := ceilingPure
  value_safe := valueSafe
  ceiling_safe := ceilingSafe
  dominates input := by
    have left := Meaning.Safe.FirstOrder.toAtomic_meaning environment (.real .positive) value
      valuePure valueSafe input
    have right := Meaning.Safe.FirstOrder.toAtomic_meaning environment (.real .positive) ceiling
      ceilingPure ceilingSafe input
    exact left.symm ▸ right.symm ▸ bound (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)

/-- A semantic ceiling gives the original raw observation at every first-order
input. -/
@[trust_claim] theorem CeilingFact.atAtomic {Γ : Ctx} {value ceiling : Γ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) (environment : FirstOrderContext Γ) (input : Env base Γ) :
    le (value.eval base fact.value_pure input).val
      (ceiling.eval base fact.ceiling_pure input).val := by
  have left := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment (.real .positive) value
    fact.value_pure fact.value_safe input
  have right := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment (.real .positive)
    ceiling fact.ceiling_pure fact.ceiling_safe input
  exact left ▸ right ▸ fact.dominates (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)

/-- A ceiling moves through a call's substitution, whose entries are pure and
safe everywhere: one fact per constructor serves every call of it. -/
@[trust_claim] theorem CeilingFact.subst {Δ Γ : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) (substitution : Substitution Δ Γ)
    (substitutionPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (substitution boundVar))
    (images : ∀ {τ : Ty} (boundVar : Var Δ τ),
      Meaning.Safe (substitution boundVar) Probability.Measure.Set.univ) :
    CeilingFact (value.subst substitution) (ceiling.subst substitution) where
  value_pure := subst_pure fact.value_pure substitution substitutionPure
  ceiling_pure := subst_pure fact.ceiling_pure substitution substitutionPure
  value_safe := Meaning.Safe.subst value substitution images fact.value_safe
  ceiling_safe := Meaning.Safe.subst ceiling substitution images fact.ceiling_safe
  dominates input := by
    let original :=
      Traversal.assemble (fun boundVar => meaning (substitution boundVar) (images boundVar)) input
    have agreement : ∀ {τ : Ty} (boundVar : Var Δ τ),
        meaning (substitution boundVar) (images boundVar) input =
          Types.lookup boundVar original := fun boundVar =>
            (Traversal.lookup_assemble
              (fun boundVar => meaning (substitution boundVar) (images boundVar)) boundVar
              input).symm
    rw [Meaning.Safe.Meaning.subst_at value fact.value_safe substitution images _ input original
        agreement,
      Meaning.Safe.Meaning.subst_at ceiling fact.ceiling_safe substitution images _ input original
        agreement]
    exact fact.dominates original

/-- Equal pure phrases evaluate alike, whatever their purity proofs. -/
@[trust_claim] theorem eval_congr {Γ : Ctx} {τ : Ty} {left right : Γ ⊢ τ} (same : left = right)
    (leftPure : Pure left) (rightPure : Pure right) :
    left.eval base leftPure = right.eval base rightPure := by
  subst same
  rfl

/-- A pure phrase weakened beneath one binder evaluates to itself below it. -/
@[trust_claim] theorem eval_weaken_pure {Γ : Ctx} {τ : Ty} (bound : Ty) {phrase : Γ ⊢ τ}
    (pure : Pure phrase) (weakenedPure : Pure (phrase.weaken bound)) (value : bound.denote base)
    (input : Env base Γ) :
    (phrase.weaken bound).eval base weakenedPure (value, input) = phrase.eval base pure input := by
  have renamed :=
    congrFun (Phrase.eval_rename base phrase (Renaming.weaken bound) weakenedPure) (value, input)
  simp only [JDen.comap, Renaming.eval_weaken] at renamed
  exact renamed

/-- At a call, a ceiling reads no draw when it unfolds to a peak called
through the callee's parameters, and each argument the peak reads is a value
of the caller's scope weakened beneath the draw. The ceiling at the call is
then the peak called at those values, a term of the caller's scope, weakened.
Every step is a substitution law. -/
@[trust_claim] theorem CeilingFact.call_eq {Δ Δg : Ctx} {ceiling : Δ ⊢ ℝ>0} {peak : Δg ⊢ ℝ>0}
    {inner : Substitution Δg Δ} (unfolds : ceiling = peak.subst inner)
    (call : Substitution Δ (ty :: context)) (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty) :
    ceiling.subst call = (peak.subst outer).weaken ty := by
  rw [unfolds, Phrase.subst_comp, Phrase.weaken, Phrase.rename_subst]
  congr 1
  funext τ boundVar
  exact reads boundVar

/-- The peak called at the caller's values is pure and safe everywhere, since
the ceiling at the call is. -/
@[trust_claim] theorem CeilingFact.call_pure {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (call : Substitution Δ (ty :: context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty) : Pure (peak.subst outer) := by
  have weakened := subst_pure fact.ceiling_pure call callPure
  rw [call_eq unfolds call outer reads, Phrase.weaken] at weakened
  exact (Phrase.admitted_rename (peak.subst outer) (Renaming.weaken ty)).symm.trans weakened

/-- The call's value is at most the peak called at the caller's values. The
call's arguments, the called value and the peak are pure, so each is safe
everywhere. -/
@[trust_claim] theorem CeilingFact.call_bound {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (call : Substitution Δ (ty :: context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty)
    (valuePure : Pure (value.subst call)) (boundPure : Pure (peak.subst outer))
    (input : (Types.environment context).Carrier) (sampled : (Types.space ty).Carrier) :
    le
      (meaning (value.subst call) (Meaning.Safe.of_pure valuePure Probability.Measure.Set.univ)
        (sampled, input)).val
      (meaning (peak.subst outer) (Meaning.Safe.of_pure boundPure Probability.Measure.Set.univ)
        input).val := by
  have images : ∀ {τ : Ty} (boundVar : Var Δ τ),
      Meaning.Safe (call boundVar) Probability.Measure.Set.univ := fun boundVar =>
        Meaning.Safe.of_pure (callPure boundVar) _
  have boundSafe := Meaning.Safe.of_pure boundPure Probability.Measure.Set.univ
  have called := fact.subst call callPure images
  have dominated := called.dominates (sampled, input)
  have moved := call_eq unfolds call outer reads
  have weakenedSafe : Meaning.Safe ((peak.subst outer).weaken ty) Probability.Measure.Set.univ :=
    moved ▸ called.ceiling_safe
  have read := congrArg (fun reading => reading (sampled, input))
    (Meaning.Safe.Meaning.meaning_congr called.ceiling_safe weakenedSafe moved)
  rw [read,
    Meaning.Safe.Meaning.weaken (peak.subst outer) boundSafe weakenedSafe sampled
      input] at dominated
  exact dominated

/-- A ceiling that reads no draw at a call bounds the call's weight at every
input. -/
@[trust_claim] theorem LikelihoodBounded.ofCallCeiling {Δ Δg : Ctx} {value ceiling : Δ ⊢ ℝ>0}
    (fact : CeilingFact value ceiling) {peak : Δg ⊢ ℝ>0} {inner : Substitution Δg Δ}
    (unfolds : ceiling = peak.subst inner) (call : Substitution Δ (ty :: context))
    (callPure : ∀ {τ : Ty} (boundVar : Var Δ τ), Pure (call boundVar))
    (outer : Substitution Δg context)
    (reads : ∀ {τ : Ty} (boundVar : Var Δg τ),
      (inner boundVar).subst call = (outer boundVar).weaken ty)
    (valuePure : Pure (value.subst call)) :
    LikelihoodBounded (.widen (e := .nonneg) rfl (value.subst call))
      (Meaning.Safe.unary (.widen (d := .positive) (e := .nonneg) rfl)
        (Meaning.Safe.of_pure valuePure Probability.Measure.Set.univ)) :=
  fun input =>
    have boundPure := fact.call_pure unfolds call callPure outer reads
    ⟨⟨(meaning (peak.subst outer) (Meaning.Safe.of_pure boundPure Probability.Measure.Set.univ)
          input).val,
        (meaning (peak.subst outer) (Meaning.Safe.of_pure boundPure Probability.Measure.Set.univ)
          input).property.left⟩,
      fun sampled => by
        rw [meaning_positiveToNNReal _ _
            (Meaning.Safe.of_pure valuePure Probability.Measure.Set.univ)]
        exact fact.call_bound unfolds call callPure outer reads valuePure boundPure input sampled⟩

/-- Rejection's bound for a positive likelihood read through the clamp,
`nnrealToReal (positiveToNNReal value)`, from a ceiling of the caller's scope. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Tools.ChurchBound.ofCeiling
    {environment : FirstOrderContext context} {result : FirstOrder ty} {value : (context, ty) ⊢ ℝ>0}
    {valuePure : Pure value} (valueSafe : Meaning.Safe value Probability.Measure.Set.univ)
    (valueMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .positive)
      value valuePure)
    (ceiling : context ⊢ ℝ>0) {ceilingPure : Pure ceiling}
    (ceilingSafe : Meaning.Safe ceiling Probability.Measure.Set.univ)
    (ceilingMeasurable : ValueMeasurable environment (.real .positive) ceiling ceilingPure)
    (dominates : ∀ input sampled,
      le (meaning value valueSafe (sampled, input)).val (meaning ceiling ceilingSafe input).val) :
    Exact.Tools.ChurchBound environment result
      (.widen (e := .all) rfl (.widen (e := .nonneg) rfl value)) where
  weight_pure := valuePure
  weight_measurable := ValueMeasurable.unary (.widen (e := .all) rfl)
    (ValueMeasurable.unary (.widen (e := .nonneg) rfl) valueMeasurable)
  weight_safe := Meaning.Safe.unary _ (Meaning.Safe.unary _ valueSafe)
  bound := ch% toReal ceiling
  bound_pure := ceilingPure
  bound_measurable := ValueMeasurable.unary (.widen (e := .all) rfl) ceilingMeasurable
  bound_safe := Meaning.Safe.unary _ ceilingSafe
  positive input := by
    simp only [phrase_eval, UnaryOp.eval]
    exact (ceiling.eval base ceilingPure input).property
  dominates input sampled := by
    simp only [phrase_eval, UnaryOp.eval]
    change le (value.eval base valuePure (sampled, input)).val
      (ceiling.eval base ceilingPure input).val
    have left := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
      (FirstOrderContext.cons result environment) (.real .positive) value valuePure valueSafe
      (sampled, input)
    have right := Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic environment (.real .positive)
      ceiling ceilingPure ceilingSafe input
    exact left ▸ right ▸ dominates (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment input)
      (Comparison.ofAtomic result sampled)

/-- A unary operation means the operation at its operand's meaning. -/
@[trust_claim] theorem meaning_unary {Γ : Ctx} {argument result : Ty} (op : UnaryOp argument result)
    (child : Γ ⊢ argument)
    (safe : Meaning.Safe (Phrase.unary op child : Γ ⊢ result) Probability.Measure.Set.univ)
    (childSafe : Meaning.Safe child Probability.Measure.Set.univ)
    (point : (Types.environment Γ).Carrier) :
    meaning (Phrase.unary op child) safe point =
      Operations.unaryValue op (meaning child childSafe point) :=
  Meaning.Safe.Values.unary_apply op child safe childSafe point

end RePPL.Inference.Density.Likelihood
