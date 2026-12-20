module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.Weighted.Unit
public import RePPL.Inference.MCMC.Stay
public import RePPL.Inference.SMC.SMCP3
public import RePPL.Inference.Core.Rules
import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.SMC.Precheck
public meta import RePPL.Inference.SMC.Precheck
public import RePPL.Inference.Weighted.Factor
public import RePPL.Inference.SMC.Factor
meta import RePPL.Inference.SMC.Factor
public import RePPL.Inference.SMC.Population.Pick
public import RePPL.Inference.Weighted.Law
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Safe.Promote
public import Probability.Inference.Population.Fold
meta import Trust.Claim
public import RePPL.Inference.SMC.Step

@[expose] public section

/-! SMC over a list supplied to the delivered program. The source and the
population each contain one `foldM`. Their certificates quantify over every
list, including the empty list. -/
set_option autoImplicit false

namespace RePPL.Inference.SMC.Prefixes

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning Ch.Surface.Derived.Fold Ch.Meaning.Space


variable {context : Ctx} {state row : Ty} {environment : FirstOrderContext context}
  {stateType : FirstOrder state} {rowType : FirstOrder row} {count : Nat} [NeZero count]

/-- Exchanging binders exchanges their runtime values and keeps the outer environment. -/
theorem rowSwap_eval {first second : Ty} (left : first.denote base) (right : second.denote base)
    (point : Env base context) :
    Laws.swap.eval base (left, right, point) = (right, left, point) := by
  apply Env.ext base
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar => cases boundVar <;> rfl

/-- Exchanging the two loop binders twice leaves the source code unchanged. -/
theorem prefixSwap_twice {grade : Grade} {output : Ty}
    (program : Code (row :: state :: context) grade output) :
    (program.rename Laws.swap).rename Laws.swap = program := by
  rw [Phrase.rename_comp]
  have same : @Renaming.comp (row :: state :: context) (state :: row :: context)
        (row :: state :: context) Laws.swap Laws.swap = @Renaming.id (row :: state :: context) := by
    funext ty boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar <;> rfl
  rw [same, Phrase.rename_id]

/-- Read the fold's source step from its weighted producer's ordinary
state-over-row reading. -/
theorem prefixStep_firstOrder {step : Code (row :: state :: context) .sfin state}
    (meaning : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment)) stateType
      (step.rename Laws.swap)) :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons stateType environment)) stateType
      step := by
  refine ⟨?_⟩
  simpa only [prefixSwap_twice] using Safe.rename _ Laws.swap meaning.safe

/-- The source and producer orders read the same runtime row and state. -/
theorem prefixStep_kernel {step : Code (row :: state :: context) .sfin state}
    (meaning : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment)) stateType
      (step.rename Laws.swap))
    (point : Env base context) (value : row.denote base) (current : state.denote base) :
    (prefixStep_firstOrder (environment := environment) (stateType := stateType)
          (rowType := rowType) meaning).kernel
        (value, current, point) = meaning.kernel (current, value, point) := by
  symm
  exact (FirstOrderInterpretation.kernel_rename_apply meaning
      (prefixStep_firstOrder (environment := environment) (stateType := stateType)
        (rowType := rowType) meaning)
      (current, value, point)).trans
    (by rw [rowSwap_eval])

def prefixPopulationStepWith
    (resampling : Code (populationTy count state :: row :: context) .prob
      (populationTy count state))
    (sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))) :
    Code (row :: populationTy count state :: context) .prob (populationTy count state) :=
  ch% (thenProgram resampling
    (laneProgram count (Weighted.Compose.reweightCode sampler))).rename Laws.swap

omit [NeZero count] in
theorem prefixPopulationStepWith_firstOrder
    {resampling : Code (populationTy count state :: row :: context) .prob
      (populationTy count state)}
    {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
    (resamplingI : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count stateType)
        (FirstOrderContext.cons rowType environment))
      (populationType count stateType) resampling)
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (.product stateType (.real .nonneg)) sampler) :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (populationType count stateType) environment))
      (populationType count stateType) (prefixPopulationStepWith resampling sampler) :=
  (thenFirstOrder (FirstOrderContext.cons rowType environment) (populationType count stateType)
      resamplingI
      (laneProgramFirstOrder (FirstOrderContext.cons rowType environment) stateType stateType count
        (Weighted.Compose.reweightCodeFirstOrder (FirstOrderContext.cons rowType environment)
          stateType stateType samplerI))).rename
    Laws.swap _

theorem prefixPopulationStepWith_law
    {resampling : Code (populationTy count state :: row :: context) .prob
      (populationTy count state)}
    {step : Code (state :: row :: context) .sfin state}
    {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
    (resamplingI : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count stateType)
        (FirstOrderContext.cons rowType environment))
      (populationType count stateType) resampling)
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment)) stateType
      step)
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (.product stateType (.real .nonneg)) sampler)
    (point : Env base context) (value : row.denote base) (target : Measure stateType.space)
    (resamplingLaw : ResampleInvariant (churchLanes count) (churchLanes count)
      (sectionAt resamplingI.kernel (value, point)))
    (weighted : ∀ current,
      ProperlyWeighted (stepI.kernel (current, value, point))
        ((samplerI.kernel) (current, value, point))) :
    StepInvariant (churchLanes count) (churchLanes count) target
      (target.bind (sectionAt stepI.kernel (value, point)))
      (((((prefixPopulationStepWith_firstOrder (environment := environment) (stateType := stateType)
          (rowType := rowType) (count := count) resamplingI samplerI).stepKernelAt
        point value)))) := by
  let rowEnvironment := FirstOrderContext.cons rowType environment
  let propagated := laneProgramFirstOrder rowEnvironment stateType stateType count
    (Weighted.Compose.reweightCodeFirstOrder rowEnvironment stateType stateType samplerI)
  let sampled := resamplingI
  let composed := thenFirstOrder rowEnvironment (populationType count stateType) sampled propagated
  have barycenters : barycenterKernel (sectionAt (samplerI.kernel) (value, point)) =
      sectionAt stepI.kernel (value, point) := by
    apply Kernel.ext
    intro current
    exact (weighted current).change
  obtain ⟨propagated', moves⟩ := Weighted.Estimators.Step.propagate_lane_law
    (environment := rowEnvironment) (currentType := stateType) (nextType := stateType) (count := count)
    (encode := fun _ : Unit => (value, point)) (first := fun _ => target)
    (second := fun _ => target.bind (sectionAt stepI.kernel (value, point)))
    (Meaning.Rewrite.LawRefines.refl _).kernelRefines
    ⟨samplerI, fun _ => by rw [barycenters]⟩
  have extended := step_invariant_comp
    (step_invariant_of_resample
      (fun draws => resamplingI.kernel_isProbability (draws, value, point)) resamplingLaw)
    (moves ())
  have same :
      ((((prefixPopulationStepWith_firstOrder (environment := environment) (stateType := stateType)
              (rowType := rowType) (count := count) resamplingI samplerI).stepKernelAt
            point value))) = sectionAt composed.kernel (value, point) := by
    apply Kernel.ext
    intro population
    change ((prefixPopulationStepWith_firstOrder (environment := environment) (stateType := stateType)
      (rowType := rowType) (count := count) resamplingI samplerI).kernel (value, population, point)) =
      composed.kernel (population, value, point)
    exact (FirstOrderInterpretation.kernel_rename_apply
        (prefixPopulationStepWith_firstOrder (environment := environment) (stateType := stateType)
          (rowType := rowType) (count := count) resamplingI samplerI)
        composed (value, population, point)).trans
      (by rw [rowSwap_eval])
  erw [same, then_kernel rowEnvironment (populationType count stateType)
    (middleType := populationType count stateType) (finalType := populationType count stateType)
    composed sampled propagated]
  exact extended

/-- Resample and extend a population by one weighted row step. -/
def prefixPopulationStep
    (sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))) :
    Code (row :: populationTy count state :: context) .prob (populationTy count state) :=
  ch% (thenProgram (resampleProgram count)
    (laneProgram count (Weighted.Compose.reweightCode sampler))).rename Laws.swap

theorem prefixPopulationStep_firstOrder
    {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (.product stateType (.real .nonneg)) sampler) :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (populationType count stateType) environment))
      (populationType count stateType) (prefixPopulationStep sampler) :=
  (thenFirstOrder (FirstOrderContext.cons rowType environment) (populationType count stateType)
      (resampleFirstOrder count (FirstOrderContext.cons rowType environment) stateType)
      (laneProgramFirstOrder (FirstOrderContext.cons rowType environment) stateType stateType count
        (Weighted.Compose.reweightCodeFirstOrder (FirstOrderContext.cons rowType environment)
          stateType stateType samplerI))).rename
    Laws.swap _

theorem prefixPopulationStep_law {step : Code (state :: row :: context) .sfin state}
    {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment)) stateType
      step)
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (.product stateType (.real .nonneg)) sampler)
    (point : Env base context) (value : row.denote base) (target : Measure stateType.space)
    (weighted : ∀ current,
      ProperlyWeighted (stepI.kernel (current, value, point))
        ((samplerI.kernel) (current, value, point))) :
    StepInvariant (churchLanes count) (churchLanes count) target
      (target.bind (sectionAt stepI.kernel (value, point)))
      (((((prefixPopulationStep_firstOrder (environment := environment) (stateType := stateType)
          (rowType := rowType) (count := count) samplerI).stepKernelAt
        point value)))) := by
  obtain ⟨same, unbiased, _⟩ := resample_law count
    (FirstOrderContext.cons rowType environment) stateType (value, point)
  exact prefixPopulationStepWith_law (environment := environment) (stateType := stateType)
    (rowType := rowType)
    (resampleFirstOrder count (FirstOrderContext.cons rowType environment) stateType) stepI samplerI
    point value target (same ▸ empirical_resample unbiased) weighted

/-- The population invariant after every runtime list, including the empty
list. The fold induction carries the source law and the reached prefix. -/
@[trust_claim] theorem prefixPopulation_law {initial : context ⊢ Measure state}
    {step : Code (row :: state :: context) .sfin state}
    {population : context ⊢ Prob (populationTy count state)}
    {move : Code (row :: populationTy count state :: context) .prob (populationTy count state)}
    {rows : context ⊢ List row} (initialI : FirstOrderInterpretation environment stateType initial)
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons stateType environment)) stateType
      step)
    (populationI : FirstOrderInterpretation environment (populationType count stateType) population)
    (moveI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (populationType count stateType) environment))
      (populationType count stateType) move)
    (rowsPure : Pure rows)
    (targetI : FirstOrderInterpretation environment stateType (Code.foldM initial step rows))
    (deliveredI : FirstOrderInterpretation environment (populationType count stateType)
      (Code.foldM population move rows))
    (point : Env base context)
    (initialLaw : EmpiricalInvariant (churchLanes count) (initialI.kernel point)
      ((populationI.kernel) point))
    (moveLaw : ∀ visited value remaining,
      Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsPure point) =
          visited ++ value :: remaining →
        StepInvariant (churchLanes count) (churchLanes count)
          ((initialI.kernel point).bind (Kernel.foldList (stepI.stepKernelAt point) visited))
          (((initialI.kernel point).bind (Kernel.foldList (stepI.stepKernelAt point) visited)).bind
            (stepI.stepKernelAt point value))
          (((moveI.stepKernelAt point value)))) :
    EmpiricalInvariant (churchLanes count) (targetI.kernel point) ((deliveredI.kernel) point) := by
  have rowsSafe : Safe rows Probability.Measure.Set.univ := Safe.of_pure rowsPure _
  rw [FirstOrderInterpretation.kernel_foldM targetI initialI stepI rowsPure rowsSafe point,
    FirstOrderInterpretation.kernel_foldM deliveredI populationI moveI rowsPure rowsSafe point]
  refine empirical_fold_rows
    (target := fun visited =>
      (initialI.kernel point).bind (Kernel.foldList (stepI.stepKernelAt point) visited))
    (Surface.Derived.ListLaw.denoteDecode base row (rows.eval base rowsPure point)) ?_ ?_
  · rw [Kernel.bind_foldList_nil]
    exact initialLaw
  · intro visited value remaining path
    rw [Kernel.bind_foldList_snoc]
    exact moveLaw visited value remaining path

@[trust_claim] theorem prefixPopulationWith_law {initial : context ⊢ Measure state}
    {step : Code (row :: state :: context) .sfin state}
    {population : context ⊢ Prob (populationTy count state)}
    {resampling : Code (populationTy count state :: row :: context) .prob
      (populationTy count state)}
    {sampler : Code (state :: row :: context) .prob (.product state (.real .nonneg))}
    {rows : context ⊢ List row} (initialI : FirstOrderInterpretation environment stateType initial)
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment)) stateType
      (step.rename Laws.swap))
    (populationI : FirstOrderInterpretation environment (populationType count stateType) population)
    (resamplingI : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count stateType)
        (FirstOrderContext.cons rowType environment))
      (populationType count stateType) resampling)
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (.product stateType (.real .nonneg)) sampler)
    (rowsPure : Pure rows)
    (targetI : FirstOrderInterpretation environment stateType (Code.foldM initial step rows))
    (deliveredI : FirstOrderInterpretation environment (populationType count stateType)
      (Code.foldM population (prefixPopulationStepWith resampling sampler) rows))
    (point : Env base context)
    (initialLaw : EmpiricalInvariant (churchLanes count) (initialI.kernel point)
      (populationI.kernel point))
    (resamplingLaw : ∀ value,
      ResampleInvariant (churchLanes count) (churchLanes count)
        (sectionAt resamplingI.kernel (value, point)))
    (weighted : ∀ value current,
      ProperlyWeighted (stepI.kernel (current, value, point))
        (samplerI.kernel (current, value, point))) :
    EmpiricalInvariant (churchLanes count) (targetI.kernel point) (deliveredI.kernel point) := by
  let sourceI := prefixStep_firstOrder (environment := environment) (stateType := stateType)
    (rowType := rowType) stepI
  refine prefixPopulation_law (environment := environment) (stateType := stateType)
    (rowType := rowType) initialI sourceI populationI
    (prefixPopulationStepWith_firstOrder (environment := environment) (stateType := stateType)
      (rowType := rowType) resamplingI samplerI)
    rowsPure targetI deliveredI point initialLaw ?_
  intro visited value remaining path
  have sourceStep : sourceI.stepKernelAt point value = sectionAt stepI.kernel (value, point) := by
    apply Kernel.ext
    intro current
    rw [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply, sectionAt_apply]
    exact prefixStep_kernel (environment := environment) (stateType := stateType)
      (rowType := rowType) stepI point value current
  rw [sourceStep]
  exact prefixPopulationStepWith_law (environment := environment) (stateType := stateType)
    (rowType := rowType) resamplingI stepI samplerI point value _ (resamplingLaw value)
    (weighted value)

variable {α : Type} {source : Space α} {encoding : Encoding source environment}

export RePPL.Inference.Weighted.Unit (swapWeighted scoreWeighted scoreWeightedSource weightedLift weightedPromote unitWeighted liftWeighted)
export RePPL.Inference.MCMC.Stay (stayInvariantAt stayInvariant)

@[macro_inline, trust_claim] def populationLift
    {program : context ⊢ Prob state}
    (population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer
      source environment count program encoding) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer
      source environment count (.lift program) encoding :=
  population.lift

@[macro_inline, trust_claim, explicit_cut] def populationPromote
    {program : context ⊢ Measure state}
    (population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer
      source environment count program encoding)
    (safe : Safe (.promote program) Probability.Measure.Set.univ) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer
      source environment count (.promote program) encoding :=
  population.promote safe

attribute [decompose lift qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw
  (precheck := RePPL.Inference.SMC.Precheck.populationLiftPrecheck) (transport := population)] populationLift
attribute [decompose promote qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw (transport := population)] populationPromote

/-! ### Bridges between the weighted keys

An exact sampler of a program gives a weighted sampler of it at unit weight
(`unitWeighted`). A weighted sampler gives a population of `count` lanes by
replicating it (`populationOfWeighted`). A population gives a weighted sampler
by picking one lane (`Requests.Population.Pick.pickAt`), ranked below unit weights. A
bridge asks again at the same program, so `derive` tries bridges after the
composition rules and never enters one whose premise it is already answering
through bridges. -/

/-- A lane picked from a population ranks below an exact sampler at unit
weight: unit weights reweight nothing. -/
def pickRank : Core.Rules.PolicyRank := { category := .weightedDraw, value := 400 }

attribute [decompose_bridge weighted → qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw
  (rank := Core.Rules.Rank.weightedUnit)] Templates.populationOfWeighted
attribute [decompose_bridge qualify RePPL.Inference.SMC.Population.Law.pickedLaneLaw → weighted
  (rank := pickRank)] RePPL.Inference.SMC.Population.Pick.pickAt

end RePPL.Inference.SMC.Prefixes
