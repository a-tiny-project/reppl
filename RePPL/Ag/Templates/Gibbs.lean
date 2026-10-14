import RePPL.Ag.Templates.MH
import Problib.Inference.Population.ConditionalBlock

/-! Shared specialization facts for an exact block refresh.

The reference is the supplied normalized sampler's own law at each caller
parameter, not a fixed counting reference. A finite block with mass `z` is
`z` times that law, including a zero-mass fiber. Against this reference the
swap's two fluxes are the same constant. When that constant is positive,
the strict Uniform decision disappears at the kernel level; its endpoint
is null. Null target fibers instead use target-a.e. invariant transport.

This prerequisite does not migrate the extended particle-Gibbs target or
replace its conditional-law contract.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates.Gibbs

open Problib.Measure Problib.Real Problib.Real.Construction Problib.Inference
open Problib.Measure.Real (Carrier borel)
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}

/-- The reference reads the supplied sampler's law at this caller parameter. -/
noncomputable def ownReference {program : context ⊢ Prob ty}
    (meaning : Interpretation environment result program) : Kernel source result.space :=
  ⟦meaning⟧.precomp encode measurable

/-- A finite block's density against its supplied normalized sampler is its
mass. Zero mass needs no normalization and imposes no constraint on the
supplied Markov fallback. -/
theorem normalizedReference_density {β : Type} {space : Space β}
    {block sampler : Measure space} (mass : NNReal)
    (total : block Set.univ = ENNReal.finite mass)
    (normalized : ∀ nonzero : mass ≠ NNReal.zero,
      sampler = Measure.normalize block (Measure.IsNormalizable.of_finite_mass total nonzero)) :
    block = sampler.withDensity (fun _ => ENNReal.finite mass) := by
  rw [Measure.withDensity_const]
  exact (block_eq_smul_sampler mass total normalized).symm

/-- The caller's finite block has constant mass density against its supplied
normalized draw's own law. Its zero-mass fallback remains unconstrained. -/
@[macro_inline] def normalizedDensity {grade : Grade} {target : Code context grade ty}
    (targetReading : Interpretation environment result target)
    {sampler : context ⊢ Prob ty} (samplerReading : Interpretation environment result sampler)
    (mass : ChurchValue environment .nnreal)
    (total : ∀ parameter, ⟦targetReading⟧ (encode parameter) Set.univ =
      ENNReal.finite (mass.eval (encode parameter)))
    (normalized : ∀ parameter, ∀ nonzero : mass.eval (encode parameter) ≠ NNReal.zero,
      ⟦samplerReading⟧ (encode parameter) = Measure.normalize
        (⟦targetReading⟧ (encode parameter))
        (Measure.IsNormalizable.of_finite_mass (total parameter) nonzero)) :
    ChurchDensityAnswer source environment result encode measurable grade target
      (ownReference (encode := encode) (measurable := measurable) samplerReading) where
  exhibit := mass.weaken result
  ledger := .nil
  holds := by
    refine law_holds_of targetReading
      ⟨fun parameter _ => ENNReal.finite (mass.eval (encode parameter)), ⟨?_, ?_⟩, ?_⟩
    · have massMeasurable : MeasurableMap source weightSpace
          (fun parameter => mass.eval (encode parameter)) :=
        MeasurableMap.comp mass.evidence.measurable measurable
      exact finite_weight_measurable
        (MeasurableMap.comp massMeasurable (Space.first_measurable _ _))
    · intro parameter
      exact normalizedReference_density _ (total parameter) (normalized parameter)
    · intro parameter current
      exact congrArg ENNReal.finite (mass.weaken_eval result current (encode parameter))

private theorem constantSwapKernel_refresh {β : Type} (space : Space β)
    (auxiliary : Kernel space space) (finite : Kernel.IsSFinite auxiliary)
    (sampler : Measure space) (law : ∀ current, auxiliary current = sampler)
    (involution : β × β → β × β)
    (involutionMeasurable : MeasurableMap (Space.product space space)
      (Space.product space space) involution)
    (swap : ∀ point, involution point = Prod.swap point)
    (density : β × β → Carrier)
    (densityMeasurable : MeasurableMap (Space.product space space) borel density)
    (flux : Carrier) (constant : ∀ point, density point = flux)
    (positive : Dedekind.lt Dedekind.zero flux) :
    involutiveKernel auxiliary finite involution involutionMeasurable
      (involutiveAccept involution density)
      (involutiveAccept_measurable _ involutionMeasurable densityMeasurable) =
        Kernel.const space sampler := by
  apply Kernel.ext
  intro current
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro function functionMeasurable
  rw [lintegral_involutiveKernel _ _ _ _ _ _ current functionMeasurable, law current]
  apply lintegral_congr
  intro drawn
  have accepted : involutiveAccept involution density (current, drawn) = ENNReal.one := by
    apply metropolisAccept_eq_one
    · change Dedekind.le (density (current, drawn)) (density (involution (current, drawn)))
      rw [constant, constant]
      exact Dedekind.le_refl flux
    · change Dedekind.lt Dedekind.zero (density (involution (current, drawn)))
      rw [constant]
      exact positive
  simp only [accepted, swap, ENNReal.one_mul, ENNReal.sub_self, ENNReal.zero_mul,
    ENNReal.add_zero]
  rfl

/-- An independent draw with a positive constant swap flux always refreshes
at the kernel level. Its strict Uniform endpoint remains a null event. -/
theorem constantFluxKernel_refresh {β : Type} (space : Space β)
    (auxiliary : Kernel space space) (finite : Kernel.IsSFinite auxiliary)
    (sampler : Measure space) (law : ∀ current, auxiliary current = sampler)
    (flux : Carrier) (positive : Dedekind.lt Dedekind.zero flux) :
    involutiveKernel auxiliary finite Prod.swap (Space.swap_measurable space space)
      (involutiveAccept Prod.swap (fun _ => flux))
      (involutiveAccept_measurable _ (Space.swap_measurable space space)
        (MeasurableMap.constant _ borel flux)) = Kernel.const space sampler :=
  constantSwapKernel_refresh space auxiliary finite sampler law Prod.swap
    (Space.swap_measurable space space) (fun _ => rfl) (fun _ => flux)
    (MeasurableMap.constant _ borel flux) flux (fun _ => rfl) positive

/-- The realized strict Uniform step has the unconditional draw's law.
No equality of the accept/reject Boolean is asserted at the endpoint. -/
theorem positiveConstantFlux_refresh {β : Type} (space : Space β)
    (sampler : Measure space) (finite : Measure.SFinite sampler)
    (flux : Carrier) (positive : Dedekind.lt Dedekind.zero flux) :
    realizedInvolutiveStep (Kernel.const space sampler) (Kernel.IsSFinite.const space finite)
      Prod.swap (Space.swap_measurable space space) (fun _ => flux)
      (MeasurableMap.constant _ borel flux) = Kernel.const space sampler := by
  rw [involutive_step_law]
  exact constantFluxKernel_refresh space _ _ sampler (fun _ => rfl) flux positive

/-- The Church swap spine at constant target mass and unit independent
proposal density. The supplied sampler is read unchanged beneath the old state. -/
noncomputable def refreshCoreReading {sampler : context ⊢ Prob ty}
    (samplerReading : Interpretation environment result sampler)
    (mass : ChurchValue environment .nnreal) :
    Interpretation (FirstOrderContext.cons result environment) result
      (involutive.body (sampler.weaken ty) Val.swap
        (.ret (mass.value.weaken ty)) (.ret (.nnrat 1))) :=
  Interpretation.involutiveStep environment result result
    (samplerReading.rename (FirstOrderContext.cons result environment) (Renaming.weaken ty))
    (swap_measurable environment result)
    (Interpretation.ret _ (mass.weaken result).evidence.measurable)
    (Interpretation.ret _ (ValueMeasurable.nnrat _ 1))

/-- A positive constant mass erases the Uniform decision in the Church
interpretation, without rewriting or inspecting the sampler hole. -/
theorem refreshCoreReading_positive {sampler : context ⊢ Prob ty}
    (samplerReading : Interpretation environment result sampler)
    (mass : ChurchValue environment .nnreal) (input : Env base context)
    (nonzero : mass.eval input ≠ NNReal.zero) :
    sectionAt ⟦refreshCoreReading samplerReading mass⟧ input =
      Kernel.const result.space (⟦samplerReading⟧ input) := by
  let auxiliary := samplerReading.rename (FirstOrderContext.cons result environment)
    (Renaming.weaken ty)
  let targetWeight := fun _ : ty.denote base => mass.eval input
  let proposalWeight := fun _ : ty.denote base × ty.denote base => NNReal.one
  have targetLaw : ∀ current,
      ⟦Interpretation.ret (mass.value.weaken ty) (mass.weaken result).evidence.measurable⟧
        (current, input) = Measure.dirac weightSpace (targetWeight current) := by
    intro current
    change Measure.dirac weightSpace ((mass.weaken result).eval (current, input)) = _
    rw [ChurchValue.weaken_eval]
  have proposalLaw : ∀ current drawn,
      ⟦Interpretation.ret (.nnrat 1)
        (ValueMeasurable.nnrat (FirstOrderContext.cons result
          (FirstOrderContext.cons result environment)) 1)⟧ (drawn, current, input) =
        Measure.dirac weightSpace (proposalWeight (current, drawn)) := by
    intro current drawn
    exact congrArg (Measure.dirac weightSpace) NNReal.ofRat_one
  have flux : involutiveFluxValue targetWeight proposalWeight =
      fun _ => NNReal.toReal (mass.eval input) := by
    funext point
    simp only [involutiveFluxValue, targetWeight, proposalWeight, NNReal.one_mul]
  have fluxMeasurable : MeasurableMap (Space.product result.space result.space) borel
      (involutiveFluxValue targetWeight proposalWeight) := by
    rw [flux]
    exact MeasurableMap.constant _ _ _
  have positive : Dedekind.lt Dedekind.zero (NNReal.toReal (mass.eval input)) := by
    simpa only [NNReal.lt, NNReal.le, NNReal.toReal_zero, Dedekind.lt] using
      (NNReal.zero_lt_iff_ne_zero _).mpr nonzero
  apply Kernel.ext
  intro current
  rw [sectionAt_apply]
  change ⟦Interpretation.involutiveStep environment result result auxiliary
      (swap_measurable environment result)
      (Interpretation.ret _ (mass.weaken result).evidence.measurable)
      (Interpretation.ret _ (ValueMeasurable.nnrat _ 1))⟧ (current, input) = _
  rw [Interpretation.involutiveStep_law auxiliary (swap_measurable environment result)
    (Interpretation.ret _ (mass.weaken result).evidence.measurable)
    (Interpretation.ret _ (ValueMeasurable.nnrat _ 1))
    targetLaw proposalLaw fluxMeasurable current]
  exact congrArg (fun kernel : Kernel result.space result.space => kernel current)
    (constantSwapKernel_refresh result.space
      (Interpretation.auxiliarySection environment result result auxiliary input)
      (Interpretation.auxiliarySectionFinite environment result result auxiliary input)
      (⟦samplerReading⟧ input)
      (fun point => by
        change ⟦auxiliary⟧ (point, input) = ⟦samplerReading⟧ input
        simp only [auxiliary, Interpretation.rename_apply, Renaming.eval_weaken])
      (involutionMap Val.swap (Val.swap_pure result.total) input)
      (involutionMap_measurable (environment := environment)
        (swap_measurable environment result) input)
      (fun _ => rfl) (involutiveFluxValue targetWeight proposalWeight) fluxMeasurable
      (NNReal.toReal (mass.eval input)) (fun point => congrFun flux point) positive)

private theorem reading_eq {left right : context ⊢ Prob ty} (same : left = right)
    (leftReading : Interpretation environment result left)
    (rightReading : Interpretation environment result right) :
    ⟦leftReading⟧ = ⟦rightReading⟧ := by
  cases same
  exact leftReading.unique rightReading

/-- Re-exhibit the exact constant-density involutive spine as the caller's
unconditional sampler. Positive fibers use its interpreted Uniform elimination;
zero fibers are null under the target. The delivered interpretation is Markov
at every input, independently of that a.e. invariance transport. -/
@[macro_inline] def refreshInvariant {grade : Grade} {target : Code context grade ty}
    (core : ChurchInvariantAnswer source environment result encode measurable target)
    {sampler : context ⊢ Prob ty} (samplerReading : Interpretation environment result sampler)
    (mass : ChurchValue environment .nnreal)
    (total : ∀ parameter : α,
      familyView source environment result encode measurable core.target parameter Set.univ =
        ENNReal.finite (mass.eval (encode parameter)))
    (code : core.exhibit = involutive.body (sampler.weaken ty) Val.swap
      (.ret (mass.value.weaken ty)) (.ret (.nnrat 1))) :
    ChurchInvariantAnswer source environment result encode measurable target :=
  aeInvariant core (sampler.weaken ty)
    ⟨samplerReading.rename (FirstOrderContext.cons result environment) (Renaming.weaken ty)⟩
    (by
      intro coreReading deliveredReading parameter
      by_cases zero : mass.eval (encode parameter) = NNReal.zero
      · have nullTarget :
            familyView source environment result encode measurable core.target parameter =
              Measure.zero result.space :=
          (Measure.eq_zero_iff_univ_eq_zero _).mpr ((total parameter).trans
            (congrArg ENNReal.finite zero))
        rw [nullTarget]
        exact Measure.zero_apply _
      · apply Measure.ae_of_forall
        intro current
        rw [reading_eq code coreReading (refreshCoreReading samplerReading mass),
          refreshCoreReading_positive samplerReading mass (encode parameter) zero]
        rw [show ⟦deliveredReading⟧ =
            ⟦samplerReading.rename (FirstOrderContext.cons result environment)
              (Renaming.weaken ty)⟧ from deliveredReading.unique _]
        simp only [sectionAt_apply, Interpretation.rename_apply, Renaming.eval_weaken,
          Kernel.const_apply])

end RePPL.Ag.Templates.Gibbs
