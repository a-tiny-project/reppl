module

public import RePPL.Inference.Exact.Presentation
public import RePPL.Inference.ADEV.Requests.Directional
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Presentation

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Inference Probability.Analysis Probability.Analysis.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Exact.Requests

section Gradient

variable {θ : Ty} (euclidean : ADEV.Requests.Directional.Euclidean θ) (valid : θ.denote base → Prop)

/-- The directional law read on a presentation. The joint certifies the
expectation of the returned value for one expectation function, and that
function is differentiated along every line. The return may read the
parameter, so its dependence is inside the differentiated function. -/
@[trust_claim] def PulledDirectionalLaw {τ : Type} {trace : Space τ}
    (joint : Kernel (euclidean.validSpace valid) trace)
    (ret : { point // valid point } × τ → selection.Carrier)
    (jet : ADEV.Requests.Directional.DirectionalJet valid) : Prop :=
  ∃ expectation : θ.denote base → selection.Carrier,
    (∀ point : { point // valid point },
        HasRealIntegral (joint point) (fun sample => ret (point, sample)) (expectation point.val)) ∧
      ∀ point : { point // valid point },
        jet.value point = expectation point.val ∧
          ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val ∧
          ∀ direction : θ.denote base,
            HasDirectionalDerivative expectation (euclidean.line point.val direction)
              (jet.derivative point direction)

/-- The directional law of a kernel is the pulled law of any presentation of
it. The integral clauses correspond by `Kernel.real_integral_map` with the
identity integrand, and the other clauses are the same statements about the
same expectation. -/
@[trust_claim] theorem gradient_of_expectation_transport
    {kernel : Kernel (euclidean.validSpace valid) (FirstOrder.real .all).space}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel)
    (jet : ADEV.Requests.Directional.DirectionalJet valid) :
    ADEV.Requests.Directional.DirectionalLaw euclidean valid kernel jet ↔
      PulledDirectionalLaw euclidean valid presentation.joint
        (fun pair => (presentation.ret pair).val) jet := by
  constructor
  · rintro ⟨expectation, integral, clauses⟩
    exact ⟨expectation,
      fun point =>
        (Kernel.real_integral_map presentation.presents (Space.comap_map Subtype.val borel)
            point).mp
          (integral point),
      clauses⟩
  · rintro ⟨expectation, integral, clauses⟩
    exact ⟨expectation,
      fun point =>
        (Kernel.real_integral_map presentation.presents (Space.comap_map Subtype.val borel)
            point).mpr
          (integral point),
      clauses⟩

/-- The gradient rule. An estimator certified for the pulled law estimates the
source's directional derivatives, so the exhibit is unchanged. -/
@[trust_claim] noncomputable def TransportRule.gradient
    {kernel : Kernel (euclidean.validSpace valid) (FirstOrder.real .all).space}
    (presentation : Kernel.Presentation.{0, 0, 0} kernel) :
    TransportRule presentation
      (Core.Guarantee.qualify
        (ADEV.Requests.Directional.directionalRequest euclidean valid (semanticValue _))
        (ADEV.Requests.Directional.churchDirectionalFamily euclidean valid)
        ADEV.Requests.Directional.estimatesJet)
      (Core.Request.request (ADEV.Requests.Directional.churchDirectionalFamily euclidean valid)
        fun joint family =>
          ∃ jet,
            PulledDirectionalLaw euclidean valid joint (fun pair => (presentation.ret pair).val)
                jet ∧ ADEV.Requests.Directional.estimatesJet jet family) where
  exhibit := id
  sound := by
    intro answer
    obtain ⟨family, ⟨jet, pulled, estimates⟩, realized⟩ := answer.holds
    exact ⟨family,
      ⟨jet, (gradient_of_expectation_transport euclidean valid presentation jet).mpr pulled,
        estimates⟩,
      realized⟩

end Gradient

end RePPL.Inference.Exact.Presentation
