import RePPL.Ag.Templates.ExactBlock
import RePPL.Ag.Templates.ParticleGibbs
import Problib.Inference.Population.ConditionalBlock

/-! A conditional exact block extends a retained path by an exact conditional
draw. The mass is a Church value at the old path and the normalized sampler is
Church probability code there. The marked lane keeps the supplied new path;
all other lanes draw from the sampler and receive the block mass. -/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous
open Problib.Measure Problib.Inference Problib.Real

section Code

variable {context : Ctx} {current next : Ty}
    {environment : FirstOrderContext context}
    {currentType : FirstOrder current} {nextType : FirstOrder next}

/-- The block mass ignores the proposed new value. -/
def blockStepMass
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal) :
    ChurchValue (FirstOrderContext.cons nextType
      (FirstOrderContext.cons currentType environment)) .nnreal :=
  mass.weaken nextType

/-- Adding the new value does not change the mass. -/
theorem blockStepMass_eval
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (newValue : next.denote base) (oldValue : current.denote base)
    (input : Env base context) :
    (blockStepMass (environment := environment) (currentType := currentType)
      (nextType := nextType) mass).eval (newValue, oldValue, input) =
      mass.eval (oldValue, input) := by
  exact ChurchValue.weaken_eval mass nextType newValue (oldValue, input)

/-- Read the block's mass at the old component of a retained path. -/
def blockPathMass
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal) :
    ChurchValue (FirstOrderContext.cons (.product currentType nextType) environment) .nnreal :=
  pathDensity environment currentType nextType
    (blockStepMass (environment := environment) (currentType := currentType)
      (nextType := nextType) mass)

/-- The path's mass is the mass at its old component. -/
theorem blockPathMass_eval
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (path : current.denote base × next.denote base) (input : Env base context) :
    (blockPathMass (environment := environment) (currentType := currentType)
      (nextType := nextType) mass).eval (path, input) = mass.eval (path.1, input) := by
  rw [blockPathMass, pathDensity_eval]
  exact blockStepMass_eval (environment := environment) (currentType := currentType)
    (nextType := nextType) mass path.2 path.1 input

end Code

section Density

variable {α : Type} {source : Space α} {context : Ctx}
    {environment : FirstOrderContext context}
    {current next : Ty} {currentType : FirstOrder current}
    {nextType : FirstOrder next} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- The exact mass is a density of the block against its normalized sampler.
This is the density premise used by the conditional path extension. -/
def exactBlockDensity {block : (context, current) ⊢ Measure next}
    {sampler : (context, current) ⊢ Prob next}
    (blockMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      nextType block)
    (samplerMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      nextType sampler)
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (total : ∀ input, ⟦blockMeaning⟧ input Set.univ = ENNReal.finite (mass.eval input))
    (normalized : ∀ input, ∀ nonzero : mass.eval input ≠ NNReal.zero,
      ⟦samplerMeaning⟧ input = Measure.normalize (⟦blockMeaning⟧ input)
        (Measure.IsNormalizable.of_finite_mass (total input) nonzero)) :
    Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType

      .sfin block
      (⟦samplerMeaning⟧.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable)
          (Encoding.extend currentType (inner := encoding)) where
  exhibit := blockStepMass (environment := environment) (currentType := currentType)
    (nextType := nextType) mass
  ledger := .nil
  holds := by
    let density : (α × current.denote base) → next.denote base → ENNReal :=
      fun pair _ => ENNReal.finite (mass.eval (pair.2, encoding.encode pair.1))
    refine law_holds_of blockMeaning ⟨density, ⟨?_, ?_⟩, ?_⟩
    · have massMeasurable : MeasurableMap (Space.product source currentType.space)
          weightSpace (fun pair => mass.eval (pair.2, encoding.encode pair.1)) :=
        MeasurableMap.comp mass.evidence.measurable
          (extendEncode_measurable currentType encoding.measurable)
      exact finite_weight_measurable
        (MeasurableMap.comp massMeasurable (Space.first_measurable _ _))
    · intro pair
      change ⟦blockMeaning⟧ (pair.2, encoding.encode pair.1) =
        (⟦samplerMeaning⟧ (pair.2, encoding.encode pair.1)).withDensity
          (fun _ => ENNReal.finite (mass.eval (pair.2, encoding.encode pair.1)))
      rw [Measure.withDensity_const]
      exact (block_eq_smul_sampler (mass.eval (pair.2, encoding.encode pair.1))
        (total _) (normalized _)).symm
    · intro pair newValue
      exact congrArg ENNReal.finite
        (blockStepMass_eval (environment := environment) (currentType := currentType)
          (nextType := nextType) mass newValue pair.2 (encoding.encode pair.1))

end Density

section BlockLaw

variable {context : Ctx} {environment : FirstOrderContext context}
    {current next : Ty} {currentType : FirstOrder current}
    {nextType : FirstOrder next}

/-- The Church path program has the exact block's semiproduct as its target.
This identifies the target used by C4's path extension with the target in
Problib's `conditional_block`. -/
theorem blockPathProgram_apply {target : context ⊢ Measure current}
    {block : (context, current) ⊢ Measure next}
    (targetMeaning : Interpretation environment currentType target)
    (blockMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      nextType block)
    (input : Env base context) :
    ⟦pathProgramInterpretation environment currentType nextType targetMeaning
      blockMeaning⟧ input =
      (⟦targetMeaning⟧ input).semiproduct
        (sectionAt ⟦blockMeaning⟧ input)
        (sectionAtFinite blockMeaning.meaning.sfinite input) := by
  rw [pathProgram_apply, Measure.semiproduct]
  exact congrArg (⟦targetMeaning⟧ input).bind (Kernel.ext fun value => by
    simp only [sectionAt_apply, pathStep_apply, Kernel.attach_apply])

/-- The mass and normalized-sampler premises instantiate Problib's
`conditional_block` at every Church context. The target is identified by
`blockPathProgram_apply`; C4 realizes this conditional step with the pinned
Church propagation used by `conditionalExactBlock`. -/
theorem conditionalExactBlock_step {target : context ⊢ Measure current}
    {block : (context, current) ⊢ Measure next}
    {sampler : (context, current) ⊢ Prob next}
    (extent : Nat)
    (targetMeaning : Interpretation environment currentType target)
    (blockMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      nextType block)
    (samplerMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      nextType sampler)
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (total : ∀ point, ⟦blockMeaning⟧ point Set.univ = ENNReal.finite (mass.eval point))
    (normalized : ∀ point, ∀ nonzero : mass.eval point ≠ NNReal.zero,
      ⟦samplerMeaning⟧ point = Measure.normalize (⟦blockMeaning⟧ point)
        (Measure.IsNormalizable.of_finite_mass (total point) nonzero))
    (input : Env base context) :
    ∃ (step : Kernel
        (populationSpace (Fin (extent + 1)) currentType.space)
        (populationSpace (Fin (extent + 1))
          (Space.product currentType.space nextType.space))),
      ∃ (lift : (conditional : Kernel currentType.space
          (markedSpace (Fin (extent + 1)) currentType.space)) →
          Kernel.IsSFinite conditional →
          Kernel (Space.product currentType.space nextType.space)
            (markedSpace (Fin (extent + 1))
              (Space.product currentType.space nextType.space))),
        ConditionalStep (Lanes.fin (extent + 1)) (Lanes.fin (extent + 1))
          (⟦targetMeaning⟧ input)
          (⟦pathProgramInterpretation environment currentType nextType
            targetMeaning blockMeaning⟧ input) step lift := by
  have massMeasurable : MeasurableMap currentType.space weightSpace
      (fun value => mass.eval (value, input)) :=
    density_value_measurable environment currentType mass input
  have totalAt : ∀ value,
      (sectionAt ⟦blockMeaning⟧ input) value Set.univ =
        ENNReal.finite (mass.eval (value, input)) := by
    intro value
    rw [sectionAt_apply]
    exact total (value, input)
  have normalizedAt : ∀ value, ∀ nonzero : mass.eval (value, input) ≠ NNReal.zero,
      (sectionAt ⟦samplerMeaning⟧ input) value =
        Measure.normalize ((sectionAt ⟦blockMeaning⟧ input) value)
          (Measure.IsNormalizable.of_finite_mass (totalAt value) nonzero) := by
    intro value nonzero
    simpa only [sectionAt_apply] using normalized (value, input) nonzero
  rw [blockPathProgram_apply]
  exact ⟨_, _, conditional_block extent (⟦targetMeaning⟧ input)
    (sectionAt ⟦blockMeaning⟧ input) (sectionAt ⟦samplerMeaning⟧ input)
    (sectionAtFinite blockMeaning.meaning.sfinite input)
    (sectionAtFinite samplerMeaning.meaning.sfinite input)
    (fun value => mass.eval (value, input)) massMeasurable totalAt normalizedAt⟩

end BlockLaw

section Template

variable {α : Type} {source : Space α} {context : Ctx}
    {environment : FirstOrderContext context} {extent : Nat}
    {current next : Ty} {currentType : FirstOrder current}
    {nextType : FirstOrder next} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- An exact block as a conditional move. The mass and normalized sampler are
premise answers; the mass becomes the density of the block against that sampler.
The conditional path program pins the retained lane and runs the normalized
sampler at every other lane. The forward step extends every path by the
sampler at the block's mass. -/
@[macro_inline] def conditionalExactBlock
    {target : context ⊢ Measure current}
    {block : (context, current) ⊢ Measure next}
    {sampler : (context, current) ⊢ Prob next}
    (targetMeaning : Nonempty (Interpretation environment currentType target))
    (blockMeaning : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) nextType block))
    (samplerMeaning : Nonempty
      (Interpretation (FirstOrderContext.cons currentType environment) nextType sampler))
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (total : ∀ input, ⟦chosen blockMeaning⟧ input Set.univ =
      ENNReal.finite (mass.eval input))
    (normalized : ∀ input, ∀ nonzero : mass.eval input ≠ NNReal.zero,
      ⟦chosen samplerMeaning⟧ input = Measure.normalize (⟦chosen blockMeaning⟧ input)
        (Measure.IsNormalizable.of_finite_mass (total input) nonzero)) :
    Encoded.ConditionalMoveAnswer extent source environment currentType
      (.product currentType nextType)
      (extendPathProgram (extent + 1) sampler
        (pathDensity environment currentType nextType
          (blockStepMass (environment := environment) (currentType := currentType)
            (nextType := nextType) mass)).value)
      target (pathProgram target block) encoding :=
  conditionalExtendPath targetMeaning samplerMeaning blockMeaning
    (exactBlockDensity (environment := environment) (currentType := currentType)
      (nextType := nextType) (encoding := encoding)
      (chosen blockMeaning) (chosen samplerMeaning) mass total normalized)

end Template

end RePPL.Ag.Templates
