module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Requests
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Inference.MetropolisHastings
public import RePPL.Inference.Exact.Weighting
public import Probability.Measure.Kernel.Precomp
meta import Trust.Claim

@[expose] public section

/-! Metropolis–Hastings as Church code.

One step draws a proposal `y` from the current state `x`, draws a Uniform `u`,
and moves to `y` when `u · w(x) < w(y)`, staying at `x` otherwise
(`Code.mhStep`). The test has no guard: at `w(x) = 0` it is the constant
`0 < w(y)`, so a state of zero weight moves to any proposal of positive weight.

The step's law at `x` is Probability's `mhKernel` for the proposal's section at
the caller's environment, with the Metropolis acceptance of `w` read at that
environment (`mhStep_delivers`). That acceptance is the Uniform mass of the same
event the program tests, so Probability's invariance theorems about `mhKernel`
hold of the delivered code. -/

set_option autoImplicit false

namespace RePPL.Ch

/-- Read a value over the state at the current state, beneath the proposal and
Uniform binders. -/
@[trust_claim] def Syntax.Binding.Renaming.mhCurrent {context : Core.Ctx} {ty : Type.Ty} :
    Renaming (ty :: context) (.real .unitInterval :: ty :: ty :: context) :=
  fun boundVar => .tail (.tail boundVar)

/-- Read a value over the state at the proposal, beneath the Uniform binder. -/
@[trust_claim] def Syntax.Binding.Renaming.mhProposed {context : Core.Ctx} {ty : Type.Ty} :
    Renaming (ty :: context) (.real .unitInterval :: ty :: ty :: context)
  | _, .head => .tail .head
  | _, .tail boundVar => .tail (.tail (.tail boundVar))

/-- Move to the proposal at `.tail .head` when `u · w(x) < w(y)`, and otherwise
stay at the current state at `.tail (.tail .head)`. -/
@[trust_claim] def Syntax.Core.Code.mhMove {context : Ctx} {ty : Type.Ty}
    (weight : (context, ty) ⊢ ℝ) : (context, ty, ty, 𝕀) ⊢ ty :=
  ch% current, proposed, uniform ⊢
    if toReal uniform * (weight.rename Binding.Renaming.mhCurrent) < (weight.rename Binding.Renaming.mhProposed)
      then proposed else current

/-- One Metropolis–Hastings step from the state at `.head`: propose, draw a
Uniform, then move or stay. -/
@[trust_claim] def Syntax.Core.Code.mhStep {context : Ctx} {ty : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (weight : (context, ty) ⊢ ℝ) : (context, ty) ⊢ Prob ty :=
  ch% do
    let proposed ← proposal
    let uniform ← Uniform
    pure (Code.mhMove weight)

@[trust_claim] theorem Syntax.Core.Code.mhMove_pure {context : Ctx} {ty : Type.Ty}
    {weight : (context, ty) ⊢ ℝ} (total : ty.total = true) (weightPure : Pure weight) :
    Pure (Code.mhMove weight) := by
  have current := (weight.admitted_rename Binding.Renaming.mhCurrent).trans weightPure
  have proposed := (weight.admitted_rename Binding.Renaming.mhProposed).trans weightPure
  change Phrase.admitted _ = true
  simp_all [Code.mhMove, Phrase.admitted, Type.Ty.total]

end RePPL.Ch

namespace RePPL.Inference.MCMC.Chain

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction Probability.Inference

/-- The move-or-stay value is measurable in the draws and the environment. -/
@[trust_claim] theorem mhMove_measurable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}
    {weight : (context, ty) ⊢ ℝ} {weightPure : Ch.Syntax.Core.Pure weight}
    (weightMeasurable : Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .all) weight weightPure) :
    Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons (.real .unitInterval)
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons result environment)))
      result (Ch.Syntax.Core.Code.mhMove weight)
      (Ch.Syntax.Core.Code.mhMove_pure result.total weightPure) := by
  let inner := Ch.Carrier.Space.FirstOrderContext.cons (.real .unitInterval)
    (Ch.Carrier.Space.FirstOrderContext.cons result
      (Ch.Carrier.Space.FirstOrderContext.cons result environment))
  intro set
  exact Ch.Meaning.Space.ValueMeasurable.ite
    (Ch.Meaning.Space.ValueMeasurable.binary (.lt .all)
      (Ch.Meaning.Space.ValueMeasurable.binary (.mul (d := .all) (e := .all) rfl)
        (Ch.Meaning.Space.ValueMeasurable.unary (.widen rfl)
          (Ch.Meaning.Space.ValueMeasurable.var inner .head))
        (Ch.Meaning.Space.ValueMeasurable.rename weightMeasurable inner
          Ch.Syntax.Binding.Renaming.mhCurrent))
      (Ch.Meaning.Space.ValueMeasurable.rename weightMeasurable inner
        Ch.Syntax.Binding.Renaming.mhProposed))
    (Ch.Meaning.Space.ValueMeasurable.var inner (.tail .head))
    (Ch.Meaning.Space.ValueMeasurable.var inner (.tail (.tail .head)))

open Classical in
/-- The move-or-stay value at a Uniform draw, a proposal and a current state. -/
@[trust_claim] theorem mhMove_eval {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    {weight : (context, ty) ⊢ ℝ} (weightPure : Ch.Syntax.Core.Pure weight)
    (pure : Ch.Syntax.Core.Pure (Ch.Syntax.Core.Code.mhMove weight))
    (draw : (ty% 𝕀).denote Ch.Carrier.Base.base) (proposed current : ty.denote Ch.Carrier.Base.base)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    (Ch.Syntax.Core.Code.mhMove weight).eval Ch.Carrier.Base.base pure
        (draw, (proposed, (current, input))) =
      if Dedekind.lt
          (Dedekind.mul draw.val (weight.eval Ch.Carrier.Base.base weightPure (current, input)).val)
          (weight.eval Ch.Carrier.Base.base weightPure (proposed, input)).val then
        proposed
      else current := by
  have currentRenamed := congrFun
    (Ch.Syntax.Core.Phrase.eval_rename Ch.Carrier.Base.base weight
      Ch.Syntax.Binding.Renaming.mhCurrent
      ((weight.admitted_rename Ch.Syntax.Binding.Renaming.mhCurrent).trans weightPure))
    (draw, (proposed, (current, input)))
  have proposedRenamed := congrFun
    (Ch.Syntax.Core.Phrase.eval_rename Ch.Carrier.Base.base weight
      Ch.Syntax.Binding.Renaming.mhProposed
      ((weight.admitted_rename Ch.Syntax.Binding.Renaming.mhProposed).trans weightPure))
    (draw, (proposed, (current, input)))
  simp only [Ch.Syntax.Core.JDen.comap] at currentRenamed proposedRenamed
  have atCurrent : Ch.Syntax.Binding.Renaming.eval Ch.Carrier.Base.base
        (Ch.Syntax.Binding.Renaming.mhCurrent (context := context) (ty := ty))
        ((draw, (proposed, (current, input))) : Ch.Syntax.Core.Env Ch.Carrier.Base.base
          (.real .unitInterval :: ty :: ty :: context)) =
      ((current, input) : Ch.Syntax.Core.Env Ch.Carrier.Base.base (ty :: context)) := by
    apply Ch.Syntax.Core.Env.ext
    intro selected boundVar
    simp only [Ch.Syntax.Binding.Renaming.eval, Ch.Syntax.Core.Var.get_tabulate]
    simp [Ch.Syntax.Binding.Renaming.mhCurrent, Ch.Syntax.Core.Var.get]
  have atProposed : Ch.Syntax.Binding.Renaming.eval Ch.Carrier.Base.base
        (Ch.Syntax.Binding.Renaming.mhProposed (context := context) (ty := ty))
        ((draw, (proposed, (current, input))) : Ch.Syntax.Core.Env Ch.Carrier.Base.base
          (.real .unitInterval :: ty :: ty :: context)) =
      ((proposed, input) : Ch.Syntax.Core.Env Ch.Carrier.Base.base (ty :: context)) := by
    apply Ch.Syntax.Core.Env.ext
    intro selected boundVar
    simp only [Ch.Syntax.Binding.Renaming.eval, Ch.Syntax.Core.Var.get_tabulate]
    cases boundVar <;> simp [Ch.Syntax.Binding.Renaming.mhProposed, Ch.Syntax.Core.Var.get] <;> rfl
  rw [atCurrent] at currentRenamed
  rw [atProposed] at proposedRenamed
  unfold Ch.Syntax.Core.Code.mhMove
  simp only [phrase_eval, Ch.Syntax.Core.UnaryOp.eval, Ch.Syntax.Core.BinaryOp.eval]
  rw [currentRenamed, proposedRenamed]
  split
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) _ = true at test
    simp only [boolIndicator, decide_eq_true_eq] at test
    exact (ite_eq_left test).symm
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _) _ = false at test
    simp only [boolIndicator, decide_eq_false_iff_not] at test
    exact (ite_eq_right test).symm

/-- Placing the state beside a fixed environment is measurable. -/
@[trust_claim] theorem atEnvironment_measurable {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} (environment : Ch.Carrier.Space.FirstOrderContext context)
    (result : Ch.Syntax.FirstOrder ty) (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    MeasurableMap result.space (Ch.Carrier.Space.FirstOrderContext.cons result environment).space
      (fun state : ty.denote Ch.Carrier.Base.base =>
        ((state, input) : Ch.Syntax.Core.Env Ch.Carrier.Base.base (ty :: context))) :=
  Space.pair_measurable (MeasurableMap.identity result.space)
    (MeasurableMap.constant result.space environment.space input)

/-- The weight read at a fixed environment is measurable in the state. -/
@[trust_claim] theorem weightSection_measurable {context : Ch.Syntax.Core.Ctx}
    {ty : Ch.Syntax.Type.Ty} {environment : Ch.Carrier.Space.FirstOrderContext context}
    {result : Ch.Syntax.FirstOrder ty} {weight : (context, ty) ⊢ ℝ}
    {weightPure : Ch.Syntax.Core.Pure weight}
    (weightMeasurable : Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .all) weight weightPure)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    MeasurableMap result.space borel
      (fun state => (weight.eval Ch.Carrier.Base.base weightPure (state, input)).val) :=
  MeasurableMap.comp (Ch.Carrier.Scalar.real_inclusion_measurable .all)
    (MeasurableMap.comp weightMeasurable (atEnvironment_measurable environment result input))

section FirstOrderSteps

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Exact.Weighting (sectionAt sectionAtFinite)

variable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
  {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}

/-- The move-or-stay value is safe everywhere when its weight is. -/
@[trust_claim] theorem Code.mhMove_safe {weight : (context, ty) ⊢ ℝ}
    (weightSafe : Ch.Meaning.Safe weight Set.univ) :
    Ch.Meaning.Safe (Ch.Syntax.Core.Code.mhMove weight) Set.univ :=
  Ch.Meaning.Safe.iteOn
    (Ch.Meaning.Safe.binary _
      (Ch.Meaning.Safe.binary _ (Ch.Meaning.Safe.unary _ (Ch.Meaning.Safe.var _))
        (Ch.Meaning.Safe.rename weight Ch.Syntax.Binding.Renaming.mhCurrent weightSafe))
      (Ch.Meaning.Safe.rename weight Ch.Syntax.Binding.Renaming.mhProposed weightSafe))
    (Ch.Meaning.Safe.var _) (Ch.Meaning.Safe.var _)

/-- The step after its proposal: the Uniform draw and the move. -/
@[trust_claim] theorem mhRest {weight : (context, ty) ⊢ ℝ}
    (weightSafe : Ch.Meaning.Safe weight Set.univ) :
    FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      result (.bind Ch.Syntax.Core.Uniform (.ret (Ch.Syntax.Core.Code.mhMove weight))) :=
  (FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind
    ⟨Ch.Meaning.Safe.ret (Code.mhMove_safe weightSafe)⟩

/-- One step is safe everywhere when its proposal and its weight are. -/
@[trust_claim] theorem mhStepFirstOrder (environment : Ch.Carrier.Space.FirstOrderContext context)
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    {weight : (context, ty) ⊢ ℝ} (weightSafe : Ch.Meaning.Safe weight Set.univ) :
    FirstOrderInterpretation (Ch.Carrier.Space.FirstOrderContext.cons result environment) result
      (Ch.Syntax.Core.Code.mhStep proposal weight) :=
  proposalMeaning.bind (mhRest (environment := environment) weightSafe)

/-- The step read from its proposal's safety has the Metropolis–Hastings kernel
of the proposal's section. -/
@[trust_claim] theorem mhStep_delivers {proposal : (context, ty) ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Ch.Syntax.Core.Pure weight}
    (weightSafe : Ch.Meaning.Safe weight Set.univ)
    (weightMeasurable : Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .all) weight weightPure)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context)
    (state : ty.denote Ch.Carrier.Base.base) :
    (mhStepFirstOrder environment proposalMeaning weightSafe).kernel (state, input) =
      mhKernel (sectionAt proposalMeaning.kernel input)
        (sectionAtFinite (FirstOrderInterpretation.kernel_isSFinite proposalMeaning) input)
        (metropolisAccept fun state =>
          (weight.eval Ch.Carrier.Base.base weightPure (state, input)).val)
        (metropolisAccept_measurable
          (weightSection_measurable (environment := environment) weightMeasurable input))
        state := by
  classical
  apply Measure.ext
  intro set setMeasurable
  refine (congrArg (fun measure : Measure _ => measure set)
    (FirstOrderInterpretation.kernel_bind_apply result (mhStepFirstOrder environment proposalMeaning
        weightSafe)
      (mhRest (environment := environment) weightSafe) (state, input))).trans ?_
  rw [Measure.bind_apply _ _ setMeasurable, apply_eq_lintegral_indicator _ setMeasurable,
    lintegral_mhKernel _ _ _ _ _
      (ENNRealMeasurable.indicator setMeasurable (ENNRealMeasurable.constant _ _))]
  apply lintegral_congr
  intro proposed
  have moveMeasurable : MeasurableMap (Ch.Syntax.FirstOrder.real .unitInterval).space result.space
      (fun draw => (Ch.Syntax.Core.Code.mhMove weight).eval Ch.Carrier.Base.base (Ch.Syntax.Core.Code.mhMove_pure result.total weightPure)
        (draw, ((proposed, (state, input)) : Ch.Syntax.Core.Env Ch.Carrier.Base.base (ty :: ty :: context)))) :=
    MeasurableMap.comp (mhMove_measurable (environment := environment) weightMeasurable)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))
  refine (congrArg (fun measure : Measure _ => measure set)
    ((FirstOrderInterpretation.kernel_bind_ret (Ch.Syntax.FirstOrder.real .unitInterval)
      (Ch.Syntax.Core.Code.mhMove_pure result.total weightPure)
      (mhRest (environment := environment) weightSafe)
      (⟨Ch.Meaning.Safe.ret (Code.mhMove_safe weightSafe)⟩ : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (.real .unitInterval)
          (Ch.Carrier.Space.FirstOrderContext.cons result (Ch.Carrier.Space.FirstOrderContext.cons result environment))) result
        (.ret (Ch.Syntax.Core.Code.mhMove weight)))
      _ moveMeasurable).trans
      (congrArg (fun law : Measure _ => law.map _ moveMeasurable)
        (FirstOrderInterpretation.kernel_uniform_apply _ _)))).trans ?_
  refine (Measure.map_apply _ _ _ setMeasurable).trans ?_
  change uniform01 _ = _
  let reading := fun point => (weight.eval Ch.Carrier.Base.base weightPure (point, input)).val
  let event : Set UnitInterval := fun draw =>
    Dedekind.lt (Dedekind.mul draw.val (reading state)) (reading proposed)
  have eventMeasurable : unitBorel.Measurable event :=
    measurable_lt (measurable_mul unitInclusion_measurable (MeasurableMap.constant _ _ _))
      (MeasurableMap.constant _ _ _)
  have accept : metropolisAccept reading (state, proposed) = uniform01 event := rfl
  have region : Set.preimage (fun draw => (Ch.Syntax.Core.Code.mhMove weight).eval Ch.Carrier.Base.base
        (Ch.Syntax.Core.Code.mhMove_pure result.total weightPure) (draw, (proposed, (state, input)))) set =
      fun draw => set (if event draw then proposed else state) := by
    apply Set.ext
    intro draw
    exact Iff.of_eq (congrArg set (mhMove_eval weightPure
      (Ch.Syntax.Core.Code.mhMove_pure result.total weightPure) draw proposed state input))
  refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
  change uniform01 _ = _
  rw [accept]
  exact uniform_moveOrStay_apply set proposed state eventMeasurable

/-! ### Steps over safety

The step read through its proposal's safety and its weight's. The weight is a
pure value, so its safety is what the move asks. -/

end FirstOrderSteps

end RePPL.Inference.MCMC.Chain

namespace RePPL.Ch

end RePPL.Ch
