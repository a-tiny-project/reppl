import RePPL.Ag.Continuous
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Substitution
import Problib.Inference.MetropolisHastings
import Problib.Measure.Kernel.Precomp
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Metropolis–Hastings as Church code.

One step draws a proposal `y` from the current state `x`, draws a Uniform `u`,
and moves to `y` when `u · w(x) < w(y)`, staying at `x` otherwise
(`Code.mhStep`). The test has no guard: at `w(x) = 0` it is the constant
`0 < w(y)`, so a state of zero weight moves to any proposal of positive weight.

The step's law at `x` is Problib's `mhKernel` for the proposal's section at
the caller's environment, with the Metropolis acceptance of `w` read at that
environment (`mhStep_law`). That acceptance is the Uniform mass of the same
event the program tests, so Problib's invariance theorems about `mhKernel`
hold of the delivered code. -/

set_option autoImplicit false

namespace RePPL.Ch

/-- Read a value over the state at the current state, beneath the proposal and
Uniform binders. -/
@[trust_claim] def Renaming.mhCurrent {context : Ctx} {ty : Ty} :
    Renaming (ty :: context) (.unitInterval :: ty :: ty :: context) :=
  fun boundVar => .tail (.tail boundVar)

/-- Read a value over the state at the proposal, beneath the Uniform binder. -/
@[trust_claim] def Renaming.mhProposed {context : Ctx} {ty : Ty} :
    Renaming (ty :: context) (.unitInterval :: ty :: ty :: context)
  | _, .head => .tail .head
  | _, .tail boundVar => .tail (.tail (.tail boundVar))

/-- Move to the proposal at `.tail .head` when `u · w(x) < w(y)`, and otherwise
stay at the current state at `.tail (.tail .head)`. -/
@[trust_claim] def Code.mhMove {context : Ctx} {ty : Ty} (weight : (context, ty) ⊢ ℝ) :
    (context, ty, ty, 𝕀) ⊢ ty :=
  .ite (.realLt
      (.realMul (.intervalToReal (.var .head)) (weight.rename Renaming.mhCurrent))
      (weight.rename Renaming.mhProposed))
    (.var (.tail .head)) (.var (.tail (.tail .head)))

/-- One Metropolis–Hastings step from the state at `.head`: propose, draw a
Uniform, then move or stay. -/
@[trust_claim] def Code.mhStep {context : Ctx} {ty : Ty} (proposal : (context, ty) ⊢ Prob ty)
    (weight : (context, ty) ⊢ ℝ) : (context, ty) ⊢ Prob ty :=
  .bind proposal (.bind Uniform (.ret (Code.mhMove weight)))

@[trust_claim] theorem Code.mhMove_pure {context : Ctx} {ty : Ty} {weight : (context, ty) ⊢ ℝ}
    (total : ty.total = true) (weightPure : Pure weight) : Pure (Code.mhMove weight) := by
  have current := (weight.admitted_rename Renaming.mhCurrent).trans weightPure
  have proposed := (weight.admitted_rename Renaming.mhProposed).trans weightPure
  change Phrase.admitted _ = true
  simp_all [Code.mhMove, Phrase.admitted, Ty.total]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction Problib.Inference

/-- The move-or-stay value is measurable in the draws and the environment. -/
@[trust_claim] theorem mhMove_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure) :
    ValueMeasurable
      (FirstOrderContext.cons .unitInterval
        (FirstOrderContext.cons result (FirstOrderContext.cons result environment)))
      result (Code.mhMove weight) (Code.mhMove_pure result.total weightPure) := by
  let inner := FirstOrderContext.cons .unitInterval
    (FirstOrderContext.cons result (FirstOrderContext.cons result environment))
  intro set
  exact ValueMeasurable.ite
    (ValueMeasurable.realLt
      (ValueMeasurable.realMul
        (ValueMeasurable.intervalToReal (ValueMeasurable.var inner .head))
        (ValueMeasurable.rename weightMeasurable inner Renaming.mhCurrent))
      (ValueMeasurable.rename weightMeasurable inner Renaming.mhProposed))
    (ValueMeasurable.var inner (.tail .head))
    (ValueMeasurable.var inner (.tail (.tail .head)))

open Classical in
/-- The move-or-stay value at a Uniform draw, a proposal and a current state. -/
@[trust_claim] theorem mhMove_eval {context : Ctx} {ty : Ty}
    {weight : (context, ty) ⊢ ℝ} (weightPure : Pure weight)
    (pure : Pure (Code.mhMove weight)) (draw : (ty% 𝕀).denote base)
    (proposed current : ty.denote base) (input : Env base context) :
    (Code.mhMove weight).eval base pure (draw, (proposed, (current, input))) =
      if Dedekind.lt (Dedekind.mul draw.val (weight.eval base weightPure (current, input)))
          (weight.eval base weightPure (proposed, input))
      then proposed else current := by
  have currentRenamed := congrFun (Phrase.eval_rename base weight Renaming.mhCurrent
    ((weight.admitted_rename Renaming.mhCurrent).trans weightPure))
    (draw, (proposed, (current, input)))
  have proposedRenamed := congrFun (Phrase.eval_rename base weight Renaming.mhProposed
    ((weight.admitted_rename Renaming.mhProposed).trans weightPure))
    (draw, (proposed, (current, input)))
  simp only [JDen.comap] at currentRenamed proposedRenamed
  have atCurrent : Renaming.eval base (Renaming.mhCurrent (context := context) (ty := ty))
      ((draw, (proposed, (current, input))) : Env base (.unitInterval :: ty :: ty :: context)) =
        ((current, input) : Env base (ty :: context)) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    simp [Renaming.mhCurrent, Var.get]
  have atProposed : Renaming.eval base (Renaming.mhProposed (context := context) (ty := ty))
      ((draw, (proposed, (current, input))) : Env base (.unitInterval :: ty :: ty :: context)) =
        ((proposed, input) : Env base (ty :: context)) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar <;> simp [Renaming.mhProposed, Var.get] <;> rfl
  rw [atCurrent] at currentRenamed
  rw [atProposed] at proposedRenamed
  unfold Code.mhMove
  simp only [Phrase.eval]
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

namespace Interpretation

/-- Interpret one step from its proposal and the measurability of its weight. -/
@[trust_claim] noncomputable def mhStep {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure) :
    Interpretation (FirstOrderContext.cons result environment) result
      (Code.mhStep proposal weight) :=
  proposalInterpretation.bind ((uniform _).bind
    (ret _ (mhMove_measurable (environment := environment) weightMeasurable)))

/-- Placing the state beside a fixed environment is measurable. -/
@[trust_claim] theorem atEnvironment_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    MeasurableMap result.space (FirstOrderContext.cons result environment).space
      (fun state : ty.denote base => ((state, input) : Env base (ty :: context))) :=
  Space.pair_measurable (MeasurableMap.identity result.space)
    (MeasurableMap.constant result.space environment.space input)

/-- The proposal as a kernel on states, at a fixed environment. -/
@[trust_claim] noncomputable def proposalSection {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (input : Env base context) : Kernel result.space result.space :=
  proposalInterpretation.meaning.kernel.precomp _
    (atEnvironment_measurable environment result input)

@[trust_claim] noncomputable def proposalSectionFinite {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    (input : Env base context) :
    Kernel.IsSFinite (proposalSection environment proposalInterpretation input) :=
  proposalInterpretation.meaning.sfinite.precomp _
    (atEnvironment_measurable environment result input)

/-- The weight read at a fixed environment is measurable in the state. -/
@[trust_claim] theorem weightSection_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    (input : Env base context) :
    MeasurableMap result.space borel
      (fun state => weight.eval base weightPure (state, input)) :=
  MeasurableMap.comp weightMeasurable (atEnvironment_measurable environment result input)

/-- One step's law at a state is Problib's Metropolis–Hastings kernel for
the proposal's section and the Metropolis acceptance of the weight, both read
at the caller's environment. -/
@[trust_claim] theorem mhStep_law {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {proposal : (context, ty) ⊢ Prob ty}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons result environment) result proposal)
    {weight : (context, ty) ⊢ ℝ} {weightPure : Pure weight}
    (weightMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .real weight weightPure)
    (input : Env base context) (state : ty.denote base) :
    (mhStep environment proposalInterpretation weightMeasurable).meaning.kernel (state, input) =
      mhKernel (proposalSection environment proposalInterpretation input)
        (proposalSectionFinite environment proposalInterpretation input)
        (metropolisAccept fun state => weight.eval base weightPure (state, input))
        (metropolisAccept_measurable
          (weightSection_measurable (environment := environment) weightMeasurable input))
        state := by
  classical
  apply Measure.ext
  intro set setMeasurable
  change (proposalInterpretation.meaning.bind
    ((uniform _).bind (ret _ (mhMove_measurable (environment := environment)
      weightMeasurable))).meaning).kernel
    ((state, input) : Env base (ty :: context)) set = _
  rw [Meaning.bind_apply, Measure.bind_apply _ _ setMeasurable,
    apply_eq_lintegral_indicator _ setMeasurable,
    lintegral_mhKernel _ _ _ _ _
      (ENNRealMeasurable.indicator setMeasurable (ENNRealMeasurable.constant _ _))]
  apply lintegral_congr
  intro proposed
  change ((uniform _).bind (ret _ (mhMove_measurable (environment := environment)
    weightMeasurable))).meaning.kernel
    ((proposed, (state, input)) : Env base (ty :: ty :: context)) set = _
  rw [bind_ret_apply]
  refine (Measure.map_apply _ _ _ setMeasurable).trans ?_
  change uniform01 _ = _
  let reading := fun point => weight.eval base weightPure (point, input)
  let event : Set UnitInterval := fun draw =>
    Dedekind.lt (Dedekind.mul draw.val (reading state)) (reading proposed)
  have eventMeasurable : unitBorel.Measurable event :=
    measurable_lt (measurable_mul unitInclusion_measurable (MeasurableMap.constant _ _ _))
      (MeasurableMap.constant _ _ _)
  have accept : metropolisAccept reading (state, proposed) = uniform01 event := rfl
  have atMostOne := metropolisAccept_le_one reading (state, proposed)
  have region : Set.preimage (fun draw => (Code.mhMove weight).eval base
        (Code.mhMove_pure result.total weightPure) (draw, (proposed, (state, input)))) set =
      fun draw => set (if event draw then proposed else state) := by
    apply Set.ext
    intro draw
    exact Iff.of_eq (congrArg set (mhMove_eval weightPure
      (Code.mhMove_pure result.total weightPure) draw proposed state input))
  refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
  change uniform01 _ = _
  rw [accept]
  by_cases here : set proposed <;> by_cases there : set state
  · have whole : (fun draw => set (if event draw then proposed else state)) = Set.univ := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there, Set.univ]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_true, ENNReal.mul_one]
    rw [whole, uniform01_univ, ENNReal.add_comm, ENNReal.sub_add_cancel]
    rw [← accept]
    exact atMostOne
  · have exact : (fun draw => set (if event draw then proposed else state)) = event := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_true, ite_false,
      ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero]
    rw [exact]
  · have rest : (fun draw => set (if event draw then proposed else state)) =
        Set.complement event := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there, Set.complement]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_true, ite_false,
      ENNReal.mul_one, ENNReal.mul_zero, ENNReal.zero_add]
    rw [rest, uniform01_isProbability.apply_complement eventMeasurable]
  · have nothing : (fun draw => set (if event draw then proposed else state)) = Set.empty := by
      apply Set.ext
      intro draw
      by_cases inside : event draw <;> simp [inside, here, there, Set.empty]
    simp only [ennrealIndicator, ennrealPiecewise, here, there, ite_false,
      ENNReal.mul_zero, ENNReal.add_zero]
    rw [nothing]
    exact Measure.empty_apply uniform01

end Interpretation

end Semantics

end RePPL.Ch
