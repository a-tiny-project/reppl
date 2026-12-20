module

public import RePPL.Api
public import RePPL.Inference.ADEV.Requests.Directional
public import RePPL.Inference.Core.Function
meta import Trust.Claim

@[expose] public section

/-! Exact derivatives of expectation families on the real carrier.

A family `p ⊢ L` over one real parameter has a kernel at every valid parameter.
The request asks for the derivative of one expectation of that kernel, delivered
as one Church function `ℝ → ℝ`. Satisfaction keeps a total extension of the
expectation, its agreement with the kernel at every valid parameter, and, at
every valid parameter, a real neighborhood inside the domain and the
epsilon-delta derivative there. The witness is the code's real evaluation.
The sampled analogue is the directional estimator request in
RePPL/Inference/ADEV/Requests/Directional.lean.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Requests.Exact

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind Probability.Analysis.Real
open RePPL.Inference.ADEV.Requests.Directional (Euclidean encodeParameter encodeParameter_measurable)
open RePPL.Inference.Exact.Plan (familyView law_view_of law_target_reading_apply)

/-- Request specification for exact deterministic derivatives of a
one-parameter real expectation family `θ ↦ ∫ integrand d(kernel θ)` over a
validity domain `valid : ℝ → Prop`, delivered as a pure λCh function `ℝ → ℝ`.

Satisfaction requires a total expectation extension matching the kernel's
integral at every valid point, an open neighborhood `IsNeighborhood valid point`
inside `valid` around each valid point (so isolated points are rejected), and
exact epsilon-delta differentiability matching the delivered function.

Underlying specification of `DerivativeFamilyAnswer`. Surface users request
exact expectation derivatives via `DerivativeFamilyAnswer` or stochastic
directional derivatives via `DirectionalAnswer`. -/
@[api requests, implicit_reducible] def derivativeFamilyRequest {ty : Ty} (result : FirstOrder ty)
    (valid : selection.Carrier → Prop) (integrand : ty.denote base → ENNReal) :
    Core.Request (Kernel (Euclidean.real.validSpace fun point => valid point.val) result.space) :=
  Core.Request.request (Core.Function.functionInterface (.real .all) (.real .all))
    fun kernel derivatives =>
      ∃ expectation : selection.Carrier → selection.Carrier,
        (∀ point, expectation point.val.val = ENNReal.toReal (lintegral (kernel point) integrand)) ∧
          ∀ point,
            valid point →
              IsNeighborhood valid point ∧
                HasDerivative expectation point
                  (derivatives (Carrier.Stock.Real.realLift point)).val

/-- Answer type alias for exact deterministic derivative code of the
expectation family `θ ↦ ∫ integrand d⟦source θ⟧` over a one-parameter real λCh
program `source : Code [.real .all] grade ty` on domain `valid`. Delivers a
pure λCh real function `ℝ → ℝ`.

Discharges safe first-order denotation of `source`, `IsNeighborhood valid` and
`HasDerivative` at every valid real parameter, and exact functional realization
by the delivered λCh exhibit.

Constructed with `derivativeFamily` or ADEV exact-derivative rules in Lean
declarations, with executable code read via `answer.impl` or `#deliver`. -/
@[api requests]
abbrev DerivativeFamilyAnswer {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    (valid : selection.Carrier → Prop) (source : Code [.real .all] grade ty)
    (integrand : ty.denote base → ENNReal) :=
  Core.Law.LawAnswer
    ((derivativeFamilyRequest result valid integrand).pullback (familyView
      (Euclidean.real.validSpace fun point => valid point.val) Euclidean.real.parameter_context
      result (encodeParameter (ty := .real .all) fun point => valid point.val)
      (encodeParameter_measurable .real fun point => valid point.val)))
    source

/-- Package one interpreted source, local analysis, and reusable derivative code.
The expectation and the derivative are real functions that only the proof
reads. Inlining keeps them out of compiled code, so a caller whose realizer
is computable gets a computable answer. -/
@[macro_inline, trust_claim] def derivativeFamily {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (valid : selection.Carrier → Prop) {source : Code [.real .all] grade ty}
    (integrand : ty.denote base → ENNReal) (expectation : selection.Carrier → selection.Carrier)
    (derivative : selection.Carrier → selection.Carrier)
    (agreement :
      ∃ interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation Euclidean.real.parameter_context result source,
        ∀ point : { point // valid point },
          expectation point.val =
            ENNReal.toReal (lintegral
              (interpretation.kernel (Carrier.Stock.Real.realLift point.val, ())) integrand))
    (neighborhood : ∀ point, valid point → IsNeighborhood valid point)
    (derivativeLaw : ∀ point, valid point → HasDerivative expectation point (derivative point))
    (realizer : Core.Request.Realizer (Core.Function.functionInterface (ty% ℝ) (ty% ℝ)) fun value =>
      Carrier.Stock.Real.realLift (derivative value.val)) :
    DerivativeFamilyAnswer result valid source integrand where
  exhibit := realizer.exhibit
  holds :=
    let ⟨interpretation, agreement⟩ := agreement
    law_view_of (measurable := encodeParameter_measurable .real fun point => valid point.val)
      interpretation
      ⟨fun value => Carrier.Stock.Real.realLift (derivative value.val),
        ⟨expectation, fun point => agreement ⟨point.val.val, point.property⟩,
          fun point inside => ⟨neighborhood point inside, derivativeLaw point inside⟩⟩,
        realizer.realization⟩

/-- The delivered scalar is the derivative of any expectation extension
agreeing with the source family on the valid domain. Satisfaction cannot choose
a different extension merely because the primal values agree at the requested
point. -/
@[trust_claim] theorem DerivativeFamilyAnswer.correct {grade : Grade} {ty : Ty}
    {result : FirstOrder ty} {valid : selection.Carrier → Prop}
    {source : Code [.real .all] grade ty} {integrand : ty.denote base → ENNReal}
    (answer : DerivativeFamilyAnswer result valid source integrand)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      Euclidean.real.parameter_context result source)
    (expectation : selection.Carrier → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      expectation point.val =
        ENNReal.toReal
          (lintegral (interpretation.kernel (Carrier.Stock.Real.realLift point.val, ())) integrand))
    (point : selection.Carrier) (inside : valid point) :
    HasDerivative expectation point
      (answer.exhibit.val.eval base answer.exhibit.property ()
        (Carrier.Stock.Real.realLift point)).val := by
  rw [answer.realization (Carrier.Stock.Real.realLift point)]
  rcases (Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction with ⟨chosen, chosenLaw, derivatives⟩
  apply (derivatives point inside).2.congr_near
  refine (derivatives point inside).1.mono fun displacement nearby => ?_
  let next : { point : (ty% ℝ).denote base // valid point.val } :=
    ⟨Carrier.Stock.Real.realLift (add point displacement), nearby⟩
  have same := law_target_reading_apply
    (measurable := encodeParameter_measurable .real fun point => valid point.val) answer
    interpretation next
  exact (chosenLaw next).trans
    ((congrArg (fun measure => ENNReal.toReal (lintegral measure integrand)) same).trans
      (agreement ⟨add point displacement, nearby⟩).symm)

end RePPL.Inference.ADEV.Requests.Exact
