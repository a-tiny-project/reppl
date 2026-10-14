import RePPL.Ag.Continuous.Differentiation
import RePPL.Ag.Density
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Exact derivatives of expectation families on the real carrier.

A family `p ⊢ L` over one real parameter has a kernel at every valid parameter.
The request asks for the derivative of one expectation of that kernel, delivered
as one Church function `ℝ → ℝ`. Satisfaction keeps a total extension of the
expectation, its agreement with the kernel at every valid parameter, and, at
every valid parameter, a real neighborhood inside the domain and the
epsilon-delta derivative there. The witness is the code's real evaluation, so
the claim is made on the reals; the term evaluator's check at every point, for
code that makes no comparison, is `functionInterface.finite`.
The sampled analogue is the directional estimator request in
RePPL/Ag/Continuous/Differentiation.lean.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Ch Ch.Semantics Problib.Measure Problib.Real
open Problib.Real.Construction.Dedekind Problib.Analysis.Real
open Continuous (Euclidean familyView law_holds_of law_target_apply encodeParameter
  encodeParameter_measurable)

/-- One runtime function delivers exact derivatives of an expectation family.
An isolated valid point cannot satisfy the neighborhood obligation. -/
@[implicit_reducible] def derivativeFamilyRequest {ty : Ty} (result : FirstOrder ty)
    (valid : selection.Carrier → Prop) (integrand : ty.denote base → ENNReal) :
    Request (Kernel (Euclidean.real.validSpace valid) result.space) :=
  request (functionInterface .real .real) fun kernel derivatives =>
    ∃ expectation : selection.Carrier → selection.Carrier,
      (∀ point, expectation point.val = ENNReal.toReal (lintegral (kernel point) integrand)) ∧
      ∀ point, valid point → IsNeighborhood valid point ∧
        HasDerivative expectation point (derivatives point)

abbrev DerivativeFamilyAnswer {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    (valid : selection.Carrier → Prop) (source : Code [.real] grade ty)
    (integrand : ty.denote base → ENNReal) :=
  Answer (churchLawSubject [.real] grade ty)
    ((derivativeFamilyRequest result valid integrand).pullback
      (familyView (Euclidean.real.validSpace valid) Euclidean.real.parameter_context result
        (encodeParameter (ty := .real) valid) (encodeParameter_measurable .real valid))) source

/-- Package one interpreted source, local analysis, and reusable derivative code.
The expectation and the derivative are real functions that only the proof
reads. Inlining keeps them out of compiled code, so a caller whose realizer
is computable gets a computable answer. -/
@[macro_inline, trust_claim] def derivativeFamily {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (valid : selection.Carrier → Prop) {source : Code [.real] grade ty}
    (integrand : ty.denote base → ENNReal)
    (expectation : selection.Carrier → selection.Carrier)
    (derivative : selection.Carrier → selection.Carrier)
    (agreement : ∃ interpretation : Interpretation Euclidean.real.parameter_context result source,
      ∀ point : { point // valid point },
        expectation point.val =
          ENNReal.toReal (lintegral (⟦interpretation⟧ (point.val, ())) integrand))
    (neighborhood : ∀ point, valid point → IsNeighborhood valid point)
    (derivativeLaw : ∀ point, valid point → HasDerivative expectation point (derivative point))
    (realizer : Realizer (functionInterface (ty% ℝ) (ty% ℝ)) derivative) :
    DerivativeFamilyAnswer result valid source integrand where
  exhibit := realizer.exhibit
  ledger := .nil
  holds :=
    let ⟨interpretation, agreement⟩ := agreement
    law_holds_of interpretation ⟨derivative,
      ⟨expectation, agreement, fun point inside =>
        ⟨neighborhood point inside, derivativeLaw point inside⟩⟩, realizer.realization⟩

/-- The delivered scalar is the derivative of any expectation extension
agreeing with the source family on the valid domain. Satisfaction cannot choose
a different extension merely because the primal values agree at the requested
point. -/
@[trust_claim] theorem DerivativeFamilyAnswer.correct {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    {valid : selection.Carrier → Prop} {source : Code [.real] grade ty}
    {integrand : ty.denote base → ENNReal}
    (answer : DerivativeFamilyAnswer result valid source integrand)
    (interpretation : Interpretation Euclidean.real.parameter_context result source)
    (expectation : selection.Carrier → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      expectation point.val =
        ENNReal.toReal (lintegral (⟦interpretation⟧ (point.val, ())) integrand))
    (point : selection.Carrier) (inside : valid point) :
    HasDerivative expectation point
      (answer.exhibit.val.eval base answer.exhibit.property () point) := by
  rw [answer.realization point]
  rcases (Request.pullback_sat _ _ _ _).mp answer.satisfaction with ⟨chosen, chosenLaw, derivatives⟩
  apply (derivatives point inside).2.congr_near
  refine (derivatives point inside).1.mono fun displacement nearby => ?_
  let next : { point // valid point } := ⟨add point displacement, nearby⟩
  have same := law_target_apply answer interpretation next
  exact (chosenLaw next).trans ((congrArg (fun measure =>
    ENNReal.toReal (lintegral measure integrand)) same).trans (agreement next).symm)

end RePPL.Ag
