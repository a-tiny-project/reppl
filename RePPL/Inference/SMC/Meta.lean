module

public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Weighted.LogEstimate
public import RePPL.Inference.SMC.SIR
public import RePPL.Inference.SMC.Particle.Gibbs
public import RePPL.Inference.SMC.Particle.Selection
public import RePPL.Inference.MCMC.Then
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Meaning.Fold.Laws
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Meta

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference Probability.Analysis
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Tools
open RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Weighting
open RePPL.Inference.Weighted.Estimate
open RePPL.Inference.Weighted.Estimators.Reciprocal
open RePPL.Inference.Weighted.LogEstimate
open RePPL.Inference.MCMC.Then
open RePPL.Inference.SMC.Forms.Population
open RePPL.Inference.SMC.Particle
open RePPL.Inference.SMC.SIR
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax
open Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Positivity

variable {α : Type} {source : Space α} {context : Ctx}

/-- Almost-surely positive total weight across an `(extent + 1)`-particle
forward population at every encoded parameter. Definitionally matches the
positivity obligation of `Selection.strictSelectionReciprocal`,
`Selection.selectionDensity`, and `Selection.selectionPaired`. -/
def TotalWeightPositive {current : Ty} (extent : Nat)
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (encoding : Encoding source environment)
    (forward : context ⊢ Prob (populationTy (extent + 1) current)) : Prop :=
  ∀ (meaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward) (parameter : α),
    (Lanes.finPopulation (meaning.kernel (encoding.encode parameter))).AE fun draws =>
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero

/-- Almost-sure positivity of every individual particle lane across an
`(extent + 1)`-particle forward population at every encoded parameter. -/
def AllLanesPositive {current : Ty} (extent : Nat)
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (encoding : Encoding source environment)
    (forward : context ⊢ Prob (populationTy (extent + 1) current)) : Prop :=
  ∀ (meaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward) (parameter : α),
    (Lanes.finPopulation (meaning.kernel (encoding.encode parameter))).AE fun draws =>
      ∀ lane : Fin (extent + 1), (draws lane).2 ≠ NNReal.zero

/-- A population transition step preserves positive total weight: from every
input population with positive total weight, the next population has positive
total weight almost surely at every encoded parameter. -/
def StepPreservesPositive {current next : Ty} (extent : Nat)
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    (encoding : Encoding source environment)
    (step : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) next)) : Prop :=
  ∀ (stepMeaning : FirstOrderInterpretation
        (FirstOrderContext.cons (populationType (extent + 1) currentType) environment)
        (populationType (extent + 1) nextType) step)
      (parameter : α) (draws : Fin (extent + 1) → current.denote base × NNReal),
    totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero →
      (Lanes.finStep (sectionAt stepMeaning.kernel (encoding.encode parameter)) draws).AE
        fun nextDraws => totalWeight (Lanes.fin (extent + 1)) nextDraws ≠ NNReal.zero

private theorem totalWeight_zero_measurable {γ : Type} (extent : Nat) (space : Space γ) :
    (populationSpace (Fin (extent + 1)) space).Measurable
      (Set.complement fun draws : Fin (extent + 1) → γ × NNReal =>
        totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) := by
  have eqCompl :
      (Set.complement fun draws : Fin (extent + 1) → γ × NNReal =>
        totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) =
      Set.complement (Set.preimage (totalWeight (Lanes.fin (extent + 1)))
        (fun weight => weight ≠ NNReal.zero)) := rfl
  rw [eqCompl]
  exact (populationSpace (Fin (extent + 1)) space).complement
    (totalWeight_measurable (Lanes.fin (extent + 1)) space
      (weight_support_measurable (MeasurableMap.identity nonnegativeBorel)))

/-- All-lanes positivity implies positive total weight. -/
@[trust_claim] theorem totalWeightPositive_of_allLanes {current : Ty} {extent : Nat}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    {encoding : Encoding source environment}
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    (allPos : AllLanesPositive extent environment currentType encoding forward) :
    TotalWeightPositive extent environment currentType encoding forward :=
  fun meaning parameter =>
    (allPos meaning parameter).mono fun _ hall =>
      totalWeight_fin_ne_zero_of_lane 0 (hall 0)

/-- An SIR population has all lanes positive almost surely whenever the
importance weight is positive almost surely under the proposal. -/
@[trust_claim] theorem allLanesPositive_sir {current : Ty} {extent : Nat}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    {encoding : Encoding source environment}
    {proposal : context ⊢ Prob current}
    (proposalMeaning : FirstOrderInterpretation environment currentType proposal)
    (weight : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        weight.eval (x, encoding.encode parameter) ≠ NNReal.zero) :
    AllLanesPositive extent environment currentType encoding
      (Code.sirPopulation (extent + 1) proposal weight.value) := by
  intro meaning parameter
  have same := FirstOrderInterpretation.kernel_congr meaning
    (sirPopulationFirstOrder (extent + 1) proposalMeaning weight) rfl
  rw [same]
  exact sirPopulation_allLanes_positive (extent + 1) proposalMeaning weight
    (encoding.encode parameter) (weightPosAe parameter)

/-- An SIR population has almost surely positive total weight whenever the
importance weight is positive almost surely under the proposal. -/
@[trust_claim] theorem totalWeightPositive_sir {current : Ty} {extent : Nat}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    {encoding : Encoding source environment}
    {proposal : context ⊢ Prob current}
    (proposalMeaning : FirstOrderInterpretation environment currentType proposal)
    (weight : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        weight.eval (x, encoding.encode parameter) ≠ NNReal.zero) :
    TotalWeightPositive extent environment currentType encoding
      (Code.sirPopulation (extent + 1) proposal weight.value) :=
  totalWeightPositive_of_allLanes (allLanesPositive_sir proposalMeaning weight weightPosAe)

/-- Binding an initial population with almost surely positive total weight into
a positivity-preserving step yields a population with almost surely positive
total weight. -/
@[trust_claim] theorem totalWeightPositive_bind {current next : Ty} {extent : Nat}
    {environment : FirstOrderContext context}
    {currentType : FirstOrder current} {nextType : FirstOrder next}
    {encoding : Encoding source environment}
    {initial : context ⊢ Prob (populationTy (extent + 1) current)}
    {step : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) next)}
    (initialMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) currentType) initial)
    (stepMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType (extent + 1) currentType) environment)
      (populationType (extent + 1) nextType) step)
    (initialPos : TotalWeightPositive extent environment currentType encoding initial)
    (stepPos : StepPreservesPositive extent environment currentType nextType encoding step) :
    TotalWeightPositive extent environment nextType encoding (.bind initial step) := by
  intro meaning parameter
  have same := FirstOrderInterpretation.kernel_congr meaning (initialMeaning.bind stepMeaning) rfl
  rw [same, FirstOrderInterpretation.kernel_bind initialMeaning stepMeaning
    (encoding.encode parameter)]
  have bindEq :
      Lanes.finPopulation ((initialMeaning.kernel (encoding.encode parameter)).bind
          (sectionAt stepMeaning.kernel (encoding.encode parameter))) =
        (Lanes.finPopulation (initialMeaning.kernel (encoding.encode parameter))).bind
          (Lanes.finStep (sectionAt stepMeaning.kernel (encoding.encode parameter))) :=
    Lanes.finPopulation_bind _ _
  change (Lanes.finPopulation ((initialMeaning.kernel (encoding.encode parameter)).bind
      (sectionAt stepMeaning.kernel (encoding.encode parameter)))).AE _
  rw [bindEq]
  exact Measure.ae_bind (totalWeight_zero_measurable extent nextType.space)
    (initialPos initialMeaning parameter)
    (fun draws hpos => stepPos stepMeaning parameter draws hpos)

/-- Sequential composition (`thenProgram`) of positivity-preserving population
steps preserves positive total weight. -/
@[trust_claim] theorem stepPreserves_then {current middle next : Ty} {extent : Nat}
    {environment : FirstOrderContext context}
    {currentType : FirstOrder current} {middleType : FirstOrder middle}
    {nextType : FirstOrder next}
    {encoding : Encoding source environment}
    {first : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) middle)}
    {second : (context, populationTy (extent + 1) middle) ⊢
      Prob (populationTy (extent + 1) next)}
    (firstMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType (extent + 1) currentType) environment)
      (populationType (extent + 1) middleType) first)
    (secondMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType (extent + 1) middleType) environment)
      (populationType (extent + 1) nextType) second)
    (firstPos : StepPreservesPositive extent environment currentType middleType encoding first)
    (secondPos : StepPreservesPositive extent environment middleType nextType encoding second) :
    StepPreservesPositive extent environment currentType nextType encoding
      (thenProgram first second) := by
  intro stepMeaning parameter draws hpos
  have secEq := then_kernel environment (populationType (extent + 1) currentType) stepMeaning
    firstMeaning secondMeaning (encoding.encode parameter)
  rw [secEq, Lanes.finStep_comp, Kernel.comp_apply]
  exact Measure.ae_bind (totalWeight_zero_measurable extent nextType.space)
    (firstPos firstMeaning parameter draws hpos)
    (fun midDraws hmid => secondPos secondMeaning parameter midDraws hmid)

/-- Multinomial resampling from any population with positive total weight
assigns every output lane the positive mean weight `W / N` almost surely. -/
@[trust_claim] theorem resample_allLanes_positive {current : Ty} {extent : Nat}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    (stepMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType (extent + 1) currentType) environment)
      (populationType (extent + 1) currentType) (resampleProgram (extent + 1)))
    (input : Env base context)
    (draws : Fin (extent + 1) → current.denote base × NNReal)
    (positive : totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    (Lanes.finStep (sectionAt stepMeaning.kernel input) draws).AE fun nextDraws =>
      ∀ lane : Fin (extent + 1), (nextDraws lane).2 ≠ NNReal.zero := by
  have same := FirstOrderInterpretation.kernel_congr stepMeaning
    (resampleFirstOrder (extent + 1) environment currentType) rfl
  have churchPos : totalWeight (churchLanes (extent + 1)) (Lanes.churchTable draws) ≠ NNReal.zero := by
    rw [Lanes.totalWeight_fin]
    have relabel : Lanes.tableFin (Lanes.churchTable draws) = draws := funext fun _ => rfl
    rwa [relabel]
  have meanPos : meanWeight (churchLanes (extent + 1)) (Lanes.churchTable draws) ≠ NNReal.zero :=
    meanWeight_ne_zero (churchLanes (extent + 1)) churchPos
  have allPosMeas : (populationSpace (Fin (extent + 1)) currentType.space).Measurable
      (fun nextDraws : Fin (extent + 1) → current.denote base × NNReal =>
        ∀ lane : Fin (extent + 1), (nextDraws lane).2 ≠ NNReal.zero) := by
    have asInter :
        (fun nextDraws : Fin (extent + 1) → current.denote base × NNReal =>
          ∀ lane : Fin (extent + 1), (nextDraws lane).2 ≠ NNReal.zero) =
        Set.iInter (fun n : Nat =>
          fun nextDraws : Fin (extent + 1) → current.denote base × NNReal =>
            (nextDraws (Fin.ofNat (extent + 1) n)).2 ≠ NNReal.zero) := by
      refine Set.ext fun nextDraws => ⟨fun hall n => hall (Fin.ofNat (extent + 1) n),
        fun hinter lane => ?_⟩
      have eqLane : Fin.ofNat (extent + 1) lane.val = lane :=
        Fin.ext (Nat.mod_eq_of_lt lane.isLt)
      have h := hinter lane.val
      dsimp only at h
      rwa [eqLane] at h
    rw [asInter]
    refine (populationSpace (Fin (extent + 1)) currentType.space).iInter fun n =>
      Space.coordinate_measurable
        (fun _ : Fin (extent + 1) => Space.product currentType.space nonnegativeBorel)
        (Fin.ofNat (extent + 1) n)
        (Space.second_measurable currentType.space nonnegativeBorel
          (weight_support_measurable (MeasurableMap.identity nonnegativeBorel)))
  have stepEq :
      Lanes.finStep (sectionAt stepMeaning.kernel input) draws =
        (ancestorKernel (extent + 1) environment currentType input (Lanes.churchTable draws)).map
          (fun parents => Lanes.tableFin fun child =>
            ((Lanes.churchTable draws (parents child)).1,
              meanWeight (churchLanes (extent + 1)) (Lanes.churchTable draws)))
          (MeasurableMap.comp (Lanes.tableFin_measurable (extent + 1))
            (MeasurableMap.comp (resample_measurable (churchLanes (extent + 1)) currentType.space)
              (Kernel.pair_left_measurable
                (source := populationSpace (Shape.Index [extent + 1]) currentType.space)
                (Lanes.churchTable draws)))) := by
    rw [Lanes.finStep_apply, Lanes.finPopulation]
    have secSame : sectionAt stepMeaning.kernel input =
        sectionAt (resampleFirstOrder (extent + 1) environment currentType).kernel input :=
      congrArg (fun k => sectionAt k input) same
    have resAt :
        sectionAt stepMeaning.kernel input (Lanes.churchTable draws) =
          (ancestorKernel (extent + 1) environment currentType input (Lanes.churchTable draws)).map
            (fun parents => fun child =>
              ((Lanes.churchTable draws (parents child)).1,
                meanWeight (churchLanes (extent + 1)) (Lanes.churchTable draws)))
            (MeasurableMap.comp (resample_measurable (churchLanes (extent + 1)) currentType.space)
              (Kernel.pair_left_measurable
                (source := populationSpace (Shape.Index [extent + 1]) currentType.space)
                (Lanes.churchTable draws))) :=
      (congrArg (fun k => k (Lanes.churchTable draws))
        (secSame.trans (resample_apply_church (extent + 1) environment currentType input))).trans
        (resample_apply (churchLanes (extent + 1))
          (ancestorKernel (extent + 1) environment currentType input) _ (Lanes.churchTable draws))
    rw [resAt]
    erw [Measure.map_comp]
  rw [stepEq]
  refine (Measure.ae_map_iff _ _ allPosMeas).mpr ?_
  exact Measure.ae_of_forall fun _ _ => meanPos

/-- Multinomial resampling (`resampleProgram`) preserves positive total weight
(in fact producing all positive lanes). -/
@[trust_claim] theorem stepPreserves_resample {current : Ty} {extent : Nat}
    {environment : FirstOrderContext context} {currentType : FirstOrder current}
    {encoding : Encoding source environment} :
    StepPreservesPositive extent environment currentType currentType encoding
      (resampleProgram (extent + 1)) :=
  fun stepMeaning parameter draws hpos =>
    (resample_allLanes_positive (environment := environment) (currentType := currentType)
      stepMeaning (encoding.encode parameter) draws hpos).mono
      fun _ hall => totalWeight_fin_ne_zero_of_lane 0 (hall 0)

private theorem exists_pos_lane_of_totalWeight_ne_zero {γ : Type} {extent : Nat}
    {draws : Fin (extent + 1) → γ × NNReal}
    (positive : totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ∃ lane : Fin (extent + 1), (draws lane).2 ≠ NNReal.zero := by
  exact Classical.byContradiction fun hnone => by
    apply positive
    apply NNReal.additiveLaws.listSum_map_eq_zero
    intro lane _
    exact Classical.byContradiction fun hne => hnone ⟨lane, hne⟩

/-- Any lane-wise transition (`laneProgram`) that maps every positively weighted
particle `(x, w)` (`w ≠ 0`) to a positively weighted particle almost surely
preserves positive total weight across the population. -/
@[trust_claim] theorem stepPreserves_laneProgram {current next : Ty} {extent : Nat}
    {environment : FirstOrderContext context}
    {currentType : FirstOrder current} {nextType : FirstOrder next}
    {encoding : Encoding source environment}
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product nextType (.real .nonneg)) lane)
    (lanePreserves : ∀ parameter (x : current.denote base) (w : NNReal),
      w ≠ NNReal.zero →
        (laneMeaning.kernel ((x, w), encoding.encode parameter)).AE fun p =>
          p.2 ≠ NNReal.zero) :
    StepPreservesPositive extent environment currentType nextType encoding
      (laneProgram (extent + 1) lane) := by
  intro stepMeaning parameter draws hpos
  obtain ⟨idx, hidx⟩ := exists_pos_lane_of_totalWeight_ne_zero hpos
  have marginals := lane_marginals_reading (environment := environment)
    currentType nextType (extent + 1) stepMeaning laneMeaning (encoding.encode parameter)
  have lanePosMeas : (Space.product nextType.space nonnegativeBorel).Measurable
      (fun draw : next.denote base × NNReal => draw.2 ≠ NNReal.zero) :=
    Space.second_measurable nextType.space nonnegativeBorel
      (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
  have idxPos :
      (Lanes.finStep (sectionAt stepMeaning.kernel (encoding.encode parameter)) draws).AE
        fun nextDraws => (nextDraws idx).2 ≠ NNReal.zero := by
    refine (Measure.ae_map_iff (fun nextDraws : Fin (extent + 1) → next.denote base × NNReal =>
        nextDraws idx)
      (Space.coordinate_measurable
        (fun _ : Fin (extent + 1) => Space.product nextType.space nonnegativeBorel) idx)
      lanePosMeas).mp ?_
    rw [Lanes.finStep_apply, Lanes.finPopulation]
    erw [Measure.map_comp]
    have coordEq :
        ((fun nextDraws : Fin (extent + 1) → next.denote base × NNReal => nextDraws idx) ∘
          Lanes.tableFin) =
          fun table : Shape.Index [extent + 1] → next.denote base × NNReal => table (idx, ()) :=
      rfl
    have marginalAt := marginals (Lanes.churchTable draws) (idx, ())
    have compMeas :
        MeasurableMap
          (populationSpace (Shape.Index [extent + 1]) nextType.space)
          (Space.product nextType.space nonnegativeBorel)
          ((fun nextDraws : Fin (extent + 1) → next.denote base × NNReal => nextDraws idx) ∘
            Lanes.tableFin) :=
      MeasurableMap.comp
        (Space.coordinate_measurable
          (fun _ : Fin (extent + 1) => Space.product nextType.space nonnegativeBorel) idx)
        (Lanes.tableFin_measurable (extent + 1))
    have mapEq :
        ((sectionAt stepMeaning.kernel (encoding.encode parameter) (Lanes.churchTable draws)).map
            ((fun nextDraws : Fin (extent + 1) → next.denote base × NNReal => nextDraws idx) ∘
              Lanes.tableFin) compMeas) =
          sectionAt laneMeaning.kernel (encoding.encode parameter)
            (Lanes.churchTable draws (idx, ())) :=
      (Measure.map_congr_function _ compMeas
        (Space.coordinate_measurable
          (fun _ : Shape.Index [extent + 1] => Space.product nextType.space nonnegativeBorel)
          (idx, ()))
        coordEq).trans marginalAt
    erw [mapEq]
    have relabel : Lanes.churchTable draws (idx, ()) = draws idx := rfl
    rw [relabel, sectionAt_apply]
    exact lanePreserves parameter (draws idx).1 (draws idx).2 hidx
  exact idxPos.mono fun _ h => totalWeight_fin_ne_zero_of_lane idx h

private theorem pathPair_pure {current next : Ty}
    (currentTotal : current.total = true) (nextTotal : next.total = true) :
    Pure (.pair (.var (.tail .head)) (.var .head) :
      Val (next :: current :: context) (.product current next)) := by
  change Phrase.admitted _ = true
  simp [Phrase.admitted, currentTotal, nextTotal]

/-- First-order reading of `Gibbs.pathStep proposal`. -/
@[trust_claim] theorem pathStepFirstOrder {current next : Ty}
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal) :
    FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (.product currentType nextType) (Gibbs.pathStep proposal) :=
  proposalMeaning.bind
    (FirstOrderInterpretation.ret (pathPair_pure currentType.total nextType.total))

/-- Kernel law of `Gibbs.pathStep proposal`: pair each draw `y` from `proposal`
with the current state `x`. -/
@[trust_claim] theorem pathStep_apply {current next : Ty}
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (x : current.denote base) (input : Env base context) :
    (pathStepFirstOrder environment currentType nextType proposalMeaning).kernel (x, input) =
      (proposalMeaning.kernel (x, input)).map (fun y => (x, y))
        (Space.pair_measurable (MeasurableMap.constant nextType.space currentType.space x)
          (MeasurableMap.identity nextType.space)) := by
  let retI : FirstOrderInterpretation
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.product currentType nextType) (.ret (.pair (.var (.tail .head)) (.var .head))) :=
    FirstOrderInterpretation.ret (pathPair_pure currentType.total nextType.total)
  refine (FirstOrderInterpretation.kernel_bind_apply nextType
      (pathStepFirstOrder environment currentType nextType proposalMeaning) retI (x, input)).trans ?_
  refine (congrArg (Measure.bind (proposalMeaning.kernel (x, input)))
      (Kernel.ext fun y => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval
      (pathPair_pure currentType.total nextType.total) retI (y, x, input)).trans ?_
  simp only [phrase_eval, Var.get]

/-- First-order reading of `Gibbs.propagateLane (Gibbs.pathStep proposal) weight.value`. -/
@[trust_claim] theorem extendPathLaneFirstOrder {current next : Ty}
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (weight : ChurchValue
      (FirstOrderContext.cons (.product currentType nextType) environment) (.real .nonneg)) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product (.product currentType nextType) (.real .nonneg))
      (Gibbs.propagateLane (Gibbs.pathStep proposal) weight.value) := by
  let weightRenamed : ChurchValue
      (FirstOrderContext.cons (.product currentType nextType)
        (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
    { value := weight.value.rename (Renaming.lift (Renaming.weaken current))
      evidence := ⟨_, ValueMeasurable.rename weight.evidence.measurable _
        (Renaming.lift (Renaming.weaken current))⟩ }
  exact Weighted.Compose.reweightCodeFirstOrder environment currentType
    (.product currentType nextType)
    (weightedProgramFirstOrder
      (environment := FirstOrderContext.cons currentType environment)
      (result := .product currentType nextType)
      (pathStepFirstOrder environment currentType nextType proposalMeaning) weightRenamed
      (Meaning.Safe.of_pure weightRenamed.evidence.pure _))

/-- First-order reading of `Gibbs.extendPathProgram count proposal weight.value`. -/
@[trust_claim] theorem extendPathProgramFirstOrder (count : Nat) {current next : Ty}
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (weight : ChurchValue
      (FirstOrderContext.cons (.product currentType nextType) environment) (.real .nonneg)) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count (.product currentType nextType))
      (Gibbs.extendPathProgram count proposal weight.value) :=
  laneProgramFirstOrder environment currentType (.product currentType nextType) count
    (extendPathLaneFirstOrder environment currentType nextType proposalMeaning weight)

/-- Path extension (`Gibbs.extendPathProgram`) preserves positive total weight
whenever the path weight is positive almost surely under the step proposal. -/
@[trust_claim] theorem stepPreserves_extendPath {current next : Ty} {extent : Nat}
    {environment : FirstOrderContext context}
    {currentType : FirstOrder current} {nextType : FirstOrder next}
    {encoding : Encoding source environment}
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (weight : ChurchValue
      (FirstOrderContext.cons (.product currentType nextType) environment) (.real .nonneg))
    (weightPosAe : ∀ parameter (x : current.denote base),
      (proposalMeaning.kernel (x, encoding.encode parameter)).AE fun y =>
        weight.eval ((x, y), encoding.encode parameter) ≠ NNReal.zero) :
    StepPreservesPositive extent environment currentType (.product currentType nextType) encoding
      (Gibbs.extendPathProgram (extent + 1) proposal weight.value) := by
  let weightRenamed : ChurchValue
      (FirstOrderContext.cons (.product currentType nextType)
        (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
    { value := weight.value.rename (Renaming.lift (Renaming.weaken current))
      evidence := ⟨_, ValueMeasurable.rename weight.evidence.measurable _
        (Renaming.lift (Renaming.weaken current))⟩ }
  let innerMeaning := weightedProgramFirstOrder
    (environment := FirstOrderContext.cons currentType environment)
    (result := .product currentType nextType)
    (pathStepFirstOrder environment currentType nextType proposalMeaning) weightRenamed
    (Meaning.Safe.of_pure weightRenamed.evidence.pure _)
  let laneMeaning := extendPathLaneFirstOrder environment currentType nextType proposalMeaning weight
  refine stepPreserves_laneProgram laneMeaning fun parameter x w wNeZero => ?_
  have laneEq :
      laneMeaning.kernel ((x, w), encoding.encode parameter) =
        (proposalMeaning.kernel (x, encoding.encode parameter)).map
          (fun y => ((x, y), NNReal.mul w (weight.eval ((x, y), encoding.encode parameter))))
          (Space.pair_measurable
            (Space.pair_measurable (MeasurableMap.constant nextType.space currentType.space x)
              (MeasurableMap.identity nextType.space))
            (weight_mul_measurable
              (MeasurableMap.constant nextType.space nonnegativeBorel w)
              (MeasurableMap.comp weight.evidence.measurable
                (Space.pair_measurable
                  (Space.pair_measurable (MeasurableMap.constant nextType.space currentType.space x)
                    (MeasurableMap.identity nextType.space))
                  (MeasurableMap.constant nextType.space environment.space
                    (encoding.encode parameter)))))) := by
    have reweightEq := Weighted.Compose.reweightCode_delivers environment currentType
      (.product currentType nextType) innerMeaning (encoding.encode parameter)
    have atPair := congrArg (fun k => k (x, w)) reweightEq
    rw [sectionAt_apply, reweight_apply, sectionAt_apply] at atPair
    refine atPair.trans ?_
    rw [weightedProgram_delivers
        (pathStepFirstOrder environment currentType nextType proposalMeaning) weightRenamed
        (Meaning.Safe.of_pure weightRenamed.evidence.pure _)
        (x, encoding.encode parameter),
      pathStep_apply environment currentType nextType proposalMeaning x (encoding.encode parameter)]
    erw [Measure.map_comp, Measure.map_comp]
    refine Measure.map_congr_function _ _ _ (funext fun y => ?_)
    refine Prod.ext rfl (congrArg (NNReal.mul w) ?_)
    change (weight.value.rename (Renaming.lift (Renaming.weaken current))).eval base
      weightRenamed.evidence.pure ((x, y), x, encoding.encode parameter) =
      weight.eval ((x, y), encoding.encode parameter)
    rw [Phrase.eval_rename]
    simp only [JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]
    rfl
  rw [laneEq]
  have posMeas : (Space.product (.product currentType.space nextType.space) nonnegativeBorel).Measurable
      (fun p : (current.denote base × next.denote base) × NNReal => p.2 ≠ NNReal.zero) :=
    Space.second_measurable _ nonnegativeBorel
      (weight_support_measurable (MeasurableMap.identity nonnegativeBorel))
  refine (Measure.ae_map_iff _ _ posMeas).mpr ?_
  exact (weightPosAe parameter x).mono fun y hy hmul =>
    (NNReal.mul_eq_zero_iff.mp hmul).elim wNeZero hy

/-- Path extension specialized directly to `Gibbs.pathDensity`, matching the
forward population produced by `Gibbs.conditionalExtendPath`. -/
@[trust_claim] theorem stepPreserves_extendPath_density {current next : Ty} {extent : Nat}
    {environment : FirstOrderContext context}
    {currentType : FirstOrder current} {nextType : FirstOrder next}
    {encoding : Encoding source environment}
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (density : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (densityPosAe : ∀ parameter (x : current.denote base),
      (proposalMeaning.kernel (x, encoding.encode parameter)).AE fun y =>
        density.eval (y, x, encoding.encode parameter) ≠ NNReal.zero) :
    StepPreservesPositive extent environment currentType (.product currentType nextType) encoding
      (Gibbs.extendPathProgram (extent + 1) proposal
        (Gibbs.pathDensity environment currentType nextType density).value) := by
  refine stepPreserves_extendPath proposalMeaning
    (Gibbs.pathDensity environment currentType nextType density) fun parameter x => ?_
  refine (densityPosAe parameter x).mono fun y hy => ?_
  have agrees :
      Gibbs.pathSubstitution.Agrees base (y, x, encoding.encode parameter)
        ((x, y), encoding.encode parameter) := by
    intro _ boundVar pureSub
    cases boundVar with
    | head =>
      change Phrase.eval base ((Val.var .head).snd) pureSub ((x, y), encoding.encode parameter) = y
      simp only [phrase_eval, Var.get]
    | tail boundVar =>
      cases boundVar with
      | head =>
        change Phrase.eval base ((Val.var .head).fst) pureSub ((x, y), encoding.encode parameter) = x
        simp only [phrase_eval, Var.get]
      | tail boundVar =>
        change Phrase.eval base (Val.var boundVar.tail) pureSub ((x, y), encoding.encode parameter) = _
        simp only [phrase_eval, Var.get]
  have evalEq :
      (Gibbs.pathDensity environment currentType nextType density).eval
          ((x, y), encoding.encode parameter) =
        density.eval (y, x, encoding.encode parameter) :=
    Phrase.eval_subst base density.value Gibbs.pathSubstitution
      (y, x, encoding.encode parameter) ((x, y), encoding.encode parameter)
      agrees
      density.evidence.pure
      (Gibbs.pathDensity environment currentType nextType density).evidence.pure
  rwa [evalEq]

/-- Runtime `Code.foldM` (matching `RunSMC.runSMC` / `Population.Fold.foldAt`)
preserves positive total weight across an arbitrary runtime list of rows
whenever the initial population has positive total weight and every row step
preserves positive total weight. -/
@[trust_claim] theorem totalWeightPositive_foldM {state row : Ty} {extent : Nat}
    {environment : FirstOrderContext context}
    {stateType : FirstOrder state} {rowType : FirstOrder row}
    {encoding : Encoding source environment}
    {initial : context ⊢ Prob (populationTy (extent + 1) state)}
    {step : Code (row :: populationTy (extent + 1) state :: context) .prob
      (populationTy (extent + 1) state)}
    {rows : Val context (.list row)}
    (initialMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) stateType) initial)
    (stepMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (populationType (extent + 1) stateType) environment))
      (populationType (extent + 1) stateType) step)
    (rowsSafe : Meaning.Safe rows Set.univ)
    (initialPos : TotalWeightPositive extent environment stateType encoding initial)
    (stepPos : ∀ parameter (r : row.denote base)
      (draws : Fin (extent + 1) → state.denote base × NNReal),
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero →
        (Lanes.finStep
          (stepMeaning.kernel.precomp (fun pop => (r, pop, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.constant _ rowType.space r)
              (Space.pair_measurable
                (MeasurableMap.identity (populationType (extent + 1) stateType).space)
                (MeasurableMap.constant _ environment.space (encoding.encode parameter)))))
          draws).AE fun nextDraws =>
            totalWeight (Lanes.fin (extent + 1)) nextDraws ≠ NNReal.zero) :
    TotalWeightPositive extent environment stateType encoding (Code.foldM initial step rows) := by
  intro meaning parameter
  let popType := populationType (extent + 1) stateType
  let envPoint := Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
    (encoding.encode parameter)
  let rowList := Ch.Meaning.FirstOrder.List.decode
    (Ch.Meaning.Safe.Meaning.meaning rows rowsSafe envPoint)
  have foldLaw :
      meaning.kernel (encoding.encode parameter) =
        ((Ch.Meaning.Space.Monad.Laws.embed .prob
            (Ch.Meaning.Space.Types.space (populationTy (extent + 1) state))
            (Ch.Meaning.Safe.Meaning.meaning (Code.foldM initial step rows) meaning.safe
              envPoint)).val).map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType) := by
    rw [FirstOrderInterpretation.kernel_apply, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
  rw [foldLaw, Ch.Meaning.Fold.Rule.foldM_embed initial step rows meaning.safe
    initialMeaning.safe stepMeaning.safe rowsSafe envPoint]
  have stepAtRow : ∀ (y : (Ch.Meaning.Space.Types.space row).Carrier)
      (μ : Probability.QuasiBorel.SFinite.Law
        (Ch.Meaning.Space.Types.space (populationTy (extent + 1) state))),
      (Lanes.finPopulation (μ.val.map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType))).AE
        (fun draws => totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) →
      (Lanes.finPopulation ((Probability.QuasiBorel.SFinite.bind μ
          (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepMeaning.safe envPoint y)).val.map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType))).AE
        (fun draws => totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) := by
    intro y μ hμ
    let r : row.denote base := Ch.Meaning.Space.Comparison.toAtomic rowType y
    let rowK : Kernel popType.space popType.space :=
      stepMeaning.kernel.precomp (fun pop => (r, pop, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.constant _ rowType.space r)
          (Space.pair_measurable (MeasurableMap.identity popType.space)
            (MeasurableMap.constant _ environment.space (encoding.encode parameter))))
    have bindStep :
        (Probability.QuasiBorel.SFinite.bind μ
            (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepMeaning.safe envPoint y)).val.map
            (Ch.Meaning.Space.Comparison.toAtomic popType)
            (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType) =
          (μ.val.map (Ch.Meaning.Space.Comparison.toAtomic popType)
            (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType)).bind rowK := by
      rw [Probability.QuasiBorel.SFinite.bind_val, Measure.map_bind, Measure.bind_map]
      refine congrArg (Measure.bind μ.val) (Kernel.ext fun point => ?_)
      rw [Kernel.map_apply, Kernel.precomp_apply]
      show ((Ch.Meaning.Space.Monad.Laws.embed .prob _
          (Ch.Meaning.Safe.Meaning.meaning step stepMeaning.safe (y, point, envPoint))).val).map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType) =
        stepMeaning.kernel (r, Ch.Meaning.Space.Comparison.toAtomic popType point,
          encoding.encode parameter)
      rw [FirstOrderInterpretation.kernel_apply, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
      exact congrArg
        (fun arg => (Ch.Meaning.Space.Monad.Laws.embed .prob _
          (Ch.Meaning.Safe.Meaning.meaning step stepMeaning.safe arg)).val.map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType))
        (Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic rowType y).symm
          (Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic popType point).symm rfl))
    rw [bindStep, Lanes.finPopulation_bind]
    exact Measure.ae_bind (totalWeight_zero_measurable extent stateType.space) hμ
      (fun draws hpos => stepPos parameter r draws hpos)
  have foldListPos : ∀ (ys : List (Ch.Meaning.Space.Types.space row).Carrier)
      (μ : Probability.QuasiBorel.SFinite.Law
        (Ch.Meaning.Space.Types.space (populationTy (extent + 1) state))),
      (Lanes.finPopulation (μ.val.map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType))).AE
        (fun draws => totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) →
      (Lanes.finPopulation ((Probability.QuasiBorel.SFinite.bind μ
          (Ch.Meaning.Fold.Rule.Fold.rest step stepMeaning.safe envPoint ys)).val.map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType))).AE
        (fun draws => totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) := by
    intro ys
    induction ys with
    | nil =>
      intro μ hμ
      have restNil : Ch.Meaning.Fold.Rule.Fold.rest step stepMeaning.safe envPoint [] =
          Probability.QuasiBorel.SFinite.unit _ := rfl
      rw [restNil, Probability.QuasiBorel.SFinite.bind_unit]
      exact hμ
    | cons y rest ih =>
      intro μ hμ
      have restCons :
          Probability.QuasiBorel.SFinite.bind μ
              (Ch.Meaning.Fold.Rule.Fold.rest step stepMeaning.safe envPoint (y :: rest)) =
            Probability.QuasiBorel.SFinite.bind
              (Probability.QuasiBorel.SFinite.bind μ
                (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepMeaning.safe envPoint y))
              (Ch.Meaning.Fold.Rule.Fold.rest step stepMeaning.safe envPoint rest) :=
        (Probability.QuasiBorel.SFinite.bind_assoc _ _ _).symm
      rw [restCons]
      exact ih _ (stepAtRow y μ hμ)
  have initOk :
      (Lanes.finPopulation (((Ch.Meaning.Space.Monad.Laws.embed .prob
          (Ch.Meaning.Space.Types.space (populationTy (extent + 1) state))
          (Ch.Meaning.Safe.Meaning.meaning initial initialMeaning.safe envPoint)).val).map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType))).AE
        (fun draws => totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) := by
    have eqInit :
        ((Ch.Meaning.Space.Monad.Laws.embed .prob
            (Ch.Meaning.Space.Types.space (populationTy (extent + 1) state))
            (Ch.Meaning.Safe.Meaning.meaning initial initialMeaning.safe envPoint)).val).map
          (Ch.Meaning.Space.Comparison.toAtomic popType)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable popType) =
        initialMeaning.kernel (encoding.encode parameter) := by
      rw [FirstOrderInterpretation.kernel_apply, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
    rw [eqInit]
    exact initialPos initialMeaning parameter
  exact foldListPos rowList _ initOk

end Positivity

section CertifiedSIR

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- Certified strict reciprocal sampler for `(extent + 1)`-particle SIR
(`Code.sir`), automatically discharging the positive-total-weight obligation
from `proposal`-almost-sure positivity of the importance weight. -/
@[macro_inline, trust_claim] def sirStrictReciprocal (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    ChurchStrictReciprocalAnswer source environment result
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding :=
  Selection.strictSelectionReciprocal
    (sirConditional extent proposalMeaning importanceDensity targetSafe)
    (sirPopulationFirstOrder (extent + 1) proposalMeaning importanceDensity.exhibit)
    targetDensity
    (totalWeightPositive_sir proposalMeaning importanceDensity.exhibit weightPosAe)

/-- Weak reciprocal sampler for `(extent + 1)`-particle SIR (`Code.sir`). -/
@[macro_inline, trust_claim] def sirReciprocal (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    ChurchReciprocalAnswer source environment result .prob
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding :=
  (sirStrictReciprocal extent proposalMeaning importanceDensity targetDensity weightPosAe
    targetSafe).weak

/-- Certified CIS (Conditional Importance Sampling) exact unbiased density
estimator for `(extent + 1)`-particle SIR (`Code.sir`): clamps a uniform lane
to the query point `z`, draws `extent` independent particles from `proposal`,
and returns `γ(z) / Ẑ_cis`. -/
@[macro_inline, trust_claim] def sirDensityEstimate (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    ChurchDensityEstimateAnswer source environment result .prob
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding :=
  Selection.selectionDensity
    (sirConditional extent proposalMeaning importanceDensity targetSafe)
    (sirPopulationFirstOrder (extent + 1) proposalMeaning importanceDensity.exhibit)
    targetDensity
    (totalWeightPositive_sir proposalMeaning importanceDensity.exhibit weightPosAe)

/-- Certified paired sampler + CIS density estimator for `(extent + 1)`-particle
SIR (`Code.sir`). -/
@[macro_inline, trust_claim] def sirPaired (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    ChurchPairedAnswer source environment result
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding :=
  Selection.selectionPaired
    (sirConditional extent proposalMeaning importanceDensity targetSafe)
    (sirPopulationFirstOrder (extent + 1) proposalMeaning importanceDensity.exhibit)
    targetDensity
    (totalWeightPositive_sir proposalMeaning importanceDensity.exhibit weightPosAe)

/-- Log-domain (`Unit ⊕ ℝ`) strict reciprocal sampler for SIR (`Code.sir`). -/
@[macro_inline, trust_claim] def sirLogStrictReciprocal (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    ChurchLogStrictReciprocalAnswer source environment result
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding :=
  logStrictReciprocalOfStrict
    (sirStrictReciprocal extent proposalMeaning importanceDensity targetDensity weightPosAe
      targetSafe)

/-- Log-domain (`Unit ⊕ ℝ`) CIS unbiased density estimator for SIR (`Code.sir`). -/
@[macro_inline, trust_claim] def sirLogDensityEstimate (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    ChurchLogDensityEstimateAnswer source environment result .prob
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding :=
  logDensityEstimateOfEstimate
    (sirDensityEstimate extent proposalMeaning importanceDensity targetDensity weightPosAe
      targetSafe)

end CertifiedSIR

section CertifiedCSMC

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context} {currentType : FirstOrder current}
  {encoding : Encoding source environment} {extent : Nat}

/-- `apply_rule`-usable CSMC strict reciprocal sampler rule for any selected
SMC population `Code.select (extent + 1) forward`. -/
@[macro_inline, trust_claim] def csmcStrictReciprocal
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment currentType encoding forward) :
    ChurchStrictReciprocalAnswer source environment currentType (Code.select (extent + 1) forward)
      reference encoding :=
  Selection.strictSelectionReciprocal conditional forwardMeaning targetDensity positive

/-- `apply_rule`-usable CSMC weak reciprocal sampler rule for
`Code.select (extent + 1) forward`. -/
@[macro_inline, trust_claim] def csmcReciprocal
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment currentType encoding forward) :
    ChurchReciprocalAnswer source environment currentType .prob (Code.select (extent + 1) forward)
      reference encoding :=
  Selection.selectionReciprocal conditional forwardMeaning targetDensity positive

/-- `apply_rule`-usable CSMC unbiased density estimator rule for
`Code.select (extent + 1) forward`. -/
@[macro_inline, trust_claim] def csmcDensityEstimate
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment currentType encoding forward) :
    ChurchDensityEstimateAnswer source environment currentType .prob
      (Code.select (extent + 1) forward) reference encoding :=
  Selection.selectionDensity conditional forwardMeaning targetDensity positive

/-- `apply_rule`-usable CSMC paired sampler + unbiased density estimator rule
for `Code.select (extent + 1) forward`. -/
@[macro_inline, trust_claim] def csmcPaired
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment currentType encoding forward) :
    ChurchPairedAnswer source environment currentType (Code.select (extent + 1) forward) reference
      encoding :=
  Selection.selectionPaired conditional forwardMeaning targetDensity positive

/-- Log-domain (`Unit ⊕ ℝ`) CSMC strict reciprocal sampler for
`Code.select (extent + 1) forward`. -/
@[macro_inline, trust_claim] def csmcLogStrictReciprocal
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment currentType encoding forward) :
    ChurchLogStrictReciprocalAnswer source environment currentType
      (Code.select (extent + 1) forward) reference encoding :=
  logStrictReciprocalOfStrict
    (csmcStrictReciprocal conditional forwardMeaning targetDensity positive)

/-- Log-domain (`Unit ⊕ ℝ`) CSMC unbiased density estimator for
`Code.select (extent + 1) forward`. -/
@[macro_inline, trust_claim] def csmcLogDensityEstimate
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment currentType encoding forward) :
    ChurchLogDensityEstimateAnswer source environment currentType .prob
      (Code.select (extent + 1) forward) reference encoding :=
  logDensityEstimateOfEstimate
    (csmcDensityEstimate conditional forwardMeaning targetDensity positive)

end CertifiedCSMC

section UnifiedPair

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Unified bidirectional meta-inference bundle for an approximate inference
program `program : context ⊢ Prob ty` against `reference`: pairs a certified
strict reciprocal sampler (forward ELBO / AIDE reverse direction) with a
certified unbiased density estimator (AIDE forward direction / stochastic SDOS). -/
structure MetaInferencePair (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : context ⊢ Prob ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) where
  reciprocal : ChurchStrictReciprocalAnswer source environment result program reference encoding
  densityEstimate : ChurchDensityEstimateAnswer source environment result .prob program reference
    encoding

namespace MetaInferencePair

variable {environment : FirstOrderContext context} {result : FirstOrder ty}
  {program : context ⊢ Prob ty} {reference : Kernel source result.space}
  {encoding : Encoding source environment}

/-- Project the weak reciprocal sampler from a meta-inference pair. -/
@[macro_inline, trust_claim] def weakReciprocal
    (pair : MetaInferencePair source environment result program reference encoding) :
    ChurchReciprocalAnswer source environment result .prob program reference encoding :=
  pair.reciprocal.weak

/-- Project the `Unit ⊕ ℝ` log-domain strict reciprocal sampler. -/
@[macro_inline, trust_claim] def logReciprocal
    (pair : MetaInferencePair source environment result program reference encoding) :
    ChurchLogStrictReciprocalAnswer source environment result program reference encoding :=
  logStrictReciprocalOfStrict pair.reciprocal

/-- Project the `Unit ⊕ ℝ` log-domain unbiased density estimator. -/
@[macro_inline, trust_claim] def logDensityEstimate
    (pair : MetaInferencePair source environment result program reference encoding) :
    ChurchLogDensityEstimateAnswer source environment result .prob program reference encoding :=
  logDensityEstimateOfEstimate pair.densityEstimate

/-- Canonical meta-inference pair for 1-step SIR + CIS. -/
@[macro_inline, trust_claim] def ofSIR (extent : Nat)
    {target : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (importanceDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (weightPosAe : ∀ parameter,
      (proposalMeaning.kernel (encoding.encode parameter)).AE fun x =>
        importanceDensity.exhibit.eval (x, encoding.encode parameter) ≠ NNReal.zero)
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    MetaInferencePair source environment result
      (Code.sir (extent + 1) proposal importanceDensity.exhibit.value) reference encoding where
  reciprocal :=
    sirStrictReciprocal extent proposalMeaning importanceDensity targetDensity weightPosAe
      targetSafe
  densityEstimate :=
    sirDensityEstimate extent proposalMeaning importanceDensity targetDensity weightPosAe
      targetSafe

/-- Canonical meta-inference pair for arbitrary multi-step resampled SMC + CSMC. -/
@[macro_inline, trust_claim] def ofCSMC {extent : Nat}
    {forward : context ⊢ Prob (populationTy (extent + 1) ty)}
    {target : context ⊢ Measure ty}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) result)
      forward)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result .sfin target
      reference encoding)
    (positive : TotalWeightPositive extent environment result encoding forward) :
    MetaInferencePair source environment result (Code.select (extent + 1) forward) reference
      encoding where
  reciprocal := csmcStrictReciprocal conditional forwardMeaning targetDensity positive
  densityEstimate := csmcDensityEstimate conditional forwardMeaning targetDensity positive

/-- Canonical meta-inference pair for any auxiliary-variable mixture
`let u ← mixing in component u` via forward and reverse RAVI. -/
@[macro_inline, trust_claim] def ofRAVI {latent : Ty}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    (metaProposal : (context, ty) ⊢ Prob latent)
    (latentType : FirstOrder latent := by first | assumption | first_order)
    (latentReference : Kernel source latentType.space := by stock_reference)
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingSampler : Exact.Encoded.SampleAnswer source environment mixing encoding)
    (componentSampler : Exact.Encoded.SampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) component
      (Encoding.extend latentType (inner := encoding)))
    (metaSampler : Exact.Encoded.SampleAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) metaProposal
      (Encoding.extend result (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob
      mixing latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer
      (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProposal
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProposal)
    (fwdSupport : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target))
    (revSupport : RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    MetaInferencePair source environment result (.bind mixing component) reference encoding where
  reciprocal :=
    raviStrictForward metaProposal latentType latentReference mixingSampler componentSampler
      mixingDensity componentDensity metaDensity mixingMeaning componentMeaning metaMeaning
      fwdSupport
  densityEstimate :=
    raviReverseRule metaProposal latentType latentReference metaSampler mixingDensity
      componentDensity metaDensity mixingMeaning componentMeaning metaMeaning revSupport

end MetaInferencePair

end UnifiedPair

end RePPL.Inference.SMC.Meta
