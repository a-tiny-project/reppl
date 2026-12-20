module
public import RePPL.Api
public meta import RePPL.Inference.Core.Tactic.SiteFold

public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.SMC.Particle.Gibbs
public import Probability.Inference.Population.ConditionalBlock

@[expose] public section

/-! A conditional exact block extends a retained path by an exact conditional
draw. The mass is a Church value at the old path and the normalized sampler is
Church probability code there. The marked lane keeps the supplied new path;
all other lanes draw from the sampler and receive the block mass. -/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.SMC.Particle.ConditionalExactBlock

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Probability.Measure Probability.Inference Probability.Real

section Code

variable {context : Ctx} {current next : Ty} {environment : FirstOrderContext context}
  {currentType : FirstOrder current} {nextType : FirstOrder next}

/-- The block mass ignores the proposed new value. -/
def blockStepMass
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg)) :
    ChurchValue (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
  mass.weaken nextType

/-- Adding the new value does not change the mass. -/
theorem blockStepMass_eval
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (newValue : next.denote base) (oldValue : current.denote base) (input : Env base context) :
    (blockStepMass (environment := environment) (currentType := currentType) (nextType := nextType)
          mass).eval
        (newValue, oldValue, input) = mass.eval (oldValue, input) := by
  exact ChurchValue.weaken_eval mass nextType newValue (oldValue, input)

end Code

section Density

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {current next : Ty} {currentType : FirstOrder current} {nextType : FirstOrder next}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- The exact mass is a density of the block against its normalized sampler.
This is the density premise used by the conditional path extension. -/
def exactBlockDensity {block : (context, current) ⊢ Measure next}
    {sampler : (context, current) ⊢ Prob next}
    (blockMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType block)
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType sampler)
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (total : ∀ input, (blockMeaning).kernel input Set.univ = ENNReal.finite (mass.eval input))
    (normalized : ∀ input,
      ∀ nonzero : mass.eval input ≠ NNReal.zero,
        (samplerMeaning).kernel input =
          Measure.normalize ((blockMeaning).kernel input)
            (Measure.IsNormalizable.of_finite_mass (total input) nonzero)) :
    Exact.Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin block
      ((samplerMeaning).kernel.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable)
      (Encoding.extend currentType (inner := encoding)) where
  exhibit := blockStepMass (environment := environment) (currentType := currentType)
    (nextType := nextType) mass
  holds := by
    let density : (α × current.denote base) → next.denote base → ENNReal := fun pair _ =>
      ENNReal.finite (mass.eval (pair.2, encoding.encode pair.1))
    refine law_view_of blockMeaning ⟨density, ⟨?_, ?_⟩, ?_⟩
    · have massMeasurable : MeasurableMap (Space.product source currentType.space) nonnegativeBorel
          (fun pair => mass.eval (pair.2, encoding.encode pair.1)) :=
        (MeasurableMap.comp mass.evidence.measurable
          (Templates.extendEncode_measurable currentType encoding.measurable))
      exact finite_weight_measurable
        (MeasurableMap.comp massMeasurable (Space.first_measurable _ _))
    · intro pair
      change (blockMeaning).kernel (pair.2, encoding.encode pair.1) =
        ((samplerMeaning).kernel (pair.2, encoding.encode pair.1)).withDensity
          (fun _ => ENNReal.finite (mass.eval (pair.2, encoding.encode pair.1)))
      rw [Measure.withDensity_const]
      exact (block_eq_smul_sampler (mass.eval (pair.2, encoding.encode pair.1)) (total _)
        (normalized _)).symm
    · intro pair newValue
      exact congrArg ENNReal.finite
        (blockStepMass_eval (environment := environment) (currentType := currentType)
          (nextType := nextType) mass newValue pair.2 (encoding.encode pair.1))

end Density

section Template

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {extent : Nat} {current next : Ty} {currentType : FirstOrder current} {nextType : FirstOrder next}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- Conditional SMC extension rule for an exact block: turns a normalized
conditional sampler and exact total mass for `block` into a
`ConditionalMoveAnswer` extending `extent + 1` particle paths from `target` to
`pathProgram target block`, pinning the reference trajectory lane while drawing
all other lanes from `sampler` weighted by `mass`.

Requires `FirstOrderInterpretation` of `block` and `sampler`, a pure `mass`
scalar matching `block`'s total mass at every input, `normalized` certifying
`sampler` equals the normalized `block` whenever `mass ≠ 0`, and `Safe target`
(inferred by `derive`).

Used when chaining conditional SMC moves with `≫` to build the `conditional`
premise of `apply_rule particleGibbs`. -/
@[api rules, macro_inline] def conditionalExactBlock {target : context ⊢ Measure current}
    {block : (context, current) ⊢ Measure next} {sampler : (context, current) ⊢ Prob next}
    (blockMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType block)
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType sampler)
    (mass : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (total : ∀ input, (blockMeaning).kernel input Set.univ = ENNReal.finite (mass.eval input))
    (normalized : ∀ input,
      ∀ nonzero : mass.eval input ≠ NNReal.zero,
        (samplerMeaning).kernel input =
          Measure.normalize ((blockMeaning).kernel input)
            (Measure.IsNormalizable.of_finite_mass (total input) nonzero))
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    Gibbs.Encoded.ConditionalMoveAnswer extent source environment
      (Gibbs.extendPathProgram (extent + 1) sampler
        (Gibbs.pathDensity environment currentType nextType
          (blockStepMass (environment := environment) (currentType := currentType)
            (nextType := nextType) mass)).value)
      target (Gibbs.pathProgram target block) encoding :=
  Gibbs.conditionalExtendPath samplerMeaning
    (exactBlockDensity (environment := environment) (currentType := currentType)
      (nextType := nextType) (encoding := encoding) blockMeaning samplerMeaning mass total
      normalized)
    targetSafe blockMeaning.safe

end Template

end RePPL.Inference.SMC.Particle.ConditionalExactBlock
