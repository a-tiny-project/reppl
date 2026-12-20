module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.ADEV.Rules.Normalize
public import RePPL.Inference.ADEV.Rules.At
public import RePPL.Inference.Exact.Encoded.Inner
public import RePPL.Inference.Exact.Integral.Kernel
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! Normalize's mass jet from an exact mass answer.

An exact Church mass answer delivers a nonnegative Church value whose meaning,
at every parameter the answer encodes, is the source's total mass. Its dual is
a jet program. Along a related curve whose steps near zero are encoded
parameters, the value along the curve is the mass along the curve. So the
relation between the value and its dual (`dualValue_related`) is the relation
between the mass and the jet that the normalize law asks for
(`massAnswer_related`). The answer's purity gives the jet's evidence.

`NormalizeMass.ofEncodedAnswer` closes normalize's obligation from such an
answer at any encoding, given coverage and admissibility along the domain. Its
conclusion does not state the encoding, so a caller names it. The registered
route `NormalizeMass.ofAnswer` takes the answer at the identity encoding, which
covers every curve. `derive` then meets three premises: the answer, the
source's normalizability, and the admissibility of the answer's value along the
domain. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.MassAnswer

open Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {side : Side} {context : Ctx} {grade : Grade} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty} {code : Code context grade ty}
  {interpretation : FirstOrderInterpretation environment result code} {α : Type} {source : Space α}
  {encoding : Exact.Encoded.Encoding source environment}

/-- At an encoded parameter, an exact mass answer's value is the source's
mass. -/
@[trust_claim] theorem massAnswer_eval
    (answer : Exact.Encoded.MassAnswer source environment code encoding)
    (weights : Exact.Mass.UnnormalizedMass interpretation.kernel) (parameter : α) :
    ((answer.exhibit.toChurchValue environment).eval (encoding.encode parameter)) = weights.mass (encoding.encode parameter) :=
  ENNReal.finite_injective ((answer.correct_eval interpretation parameter).trans (weights.total _))

/-- The consumer theorem. Along a related curve whose steps near zero are
encoded parameters, the dual of an exact mass answer's value is related to the
source's mass, wherever the value is admissible at the curve's origin. -/
@[trust_claim] theorem massAnswer_related
    (answer : Exact.Encoded.MassAnswer source environment code encoding)
    (weights : Exact.Mass.UnnormalizedMass interpretation.kernel)
    {curve : selection.Carrier → Env base context}
    {dualInput : Env base (Dual.Core.dualCtx context)}
    (related : Dual.Relation.EnvRelated side context curve dualInput)
    (covered : NearZeroOn side fun step => ∃ parameter, encoding.encode parameter = curve step)
    (admissible : Dual.Admissibility.Admissible side answer.exhibit.value
      answer.exhibit.executable (curve zero)) :
    Dual.Relation.Related side (ty% ℝ)
      (fun step => Carrier.Stock.Real.realLift (weights.mass (curve step)).toReal)
      ((Dual.Core.dualValue (Phrase.widen (Domain.le_all .nonneg) answer.exhibit.value)).eval base
        (Dual.Core.dualValue_pure answer.exhibit.executable) dualInput) := by
  have delivered : Dual.Relation.Related side (ty% ℝ)
      (fun step => Carrier.Stock.Real.realLift ((answer.exhibit.toChurchValue environment).eval (curve step)).val)
      ((Dual.Core.dualValue (Phrase.widen (Domain.le_all .nonneg) answer.exhibit.value)).eval base
        (Dual.Core.dualValue_pure answer.exhibit.executable) dualInput) := by
    have valueRelated :=
      Dual.dualValue_related answer.exhibit.value answer.exhibit.executable related admissible
    simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual, Dual.Core.unary,
      Dual.Core.Body.widen, Ty.share, phrase_eval, Var.get]
    exact Dual.Relation.RelatedReal.all_iff_scalar.mpr
      (Dual.Relation.RelatedReal.nonneg_iff_scalar.mp valueRelated)

  have agree : Dual.Relation.AgreeNear side
      (fun step => Carrier.Stock.Real.realLift ((answer.exhibit.toChurchValue environment).eval (curve step)).val)
      (fun step => Carrier.Stock.Real.realLift (weights.mass (curve step)).toReal) :=
    covered.mono fun step ⟨parameter, encoded⟩ => by
      apply Subtype.ext
      change ((answer.exhibit.toChurchValue environment).eval (curve step)).val = (weights.mass (curve step)).toReal
      rw [← encoded]
      exact congrArg NNReal.toReal (massAnswer_eval answer weights parameter)
  exact Dual.Relation.Related.congr_near (ty% ℝ) agree delivered

/-- The dual of an exact mass answer's value, as a mass jet, is pure: the dual
of a pure value is pure. -/
theorem massAnswer_pure (answer : Exact.Encoded.MassAnswer source environment code encoding) :
    Pure (Dual.Core.dualValue (Phrase.widen (Domain.le_all .nonneg) answer.exhibit.value)) :=
  Dual.Core.dualValue_pure answer.exhibit.executable

/-- An exact mass answer at the identity encoding is the source's unnormalized
mass wherever the source is normalizable: its value is the total, and a
normalizable total is not zero. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Mass.UnnormalizedMass.ofAnswer
    (answer : Exact.Encoded.MassAnswer environment.space environment code
      (Exact.Encoded.Encoding.closed environment))
    (interpretation : FirstOrderInterpretation environment result code)
    (normalizable : ∀ input, Measure.IsNormalizable (interpretation.kernel input)) :
    Exact.Mass.UnnormalizedMass interpretation.kernel where
  mass := fun input => ((answer.exhibit.toChurchValue environment).eval input)
  total := fun input => (answer.correct_eval interpretation input).symm
  positive := fun input vanishes =>
    (normalizable input).nonzero
      ((answer.correct_eval interpretation input).symm.trans (congrArg ENNReal.finite vanishes))

/-- Normalize's obligation from an exact mass answer at any encoding: the
source's positive finite mass, and the dual of the answer's value as the mass
jet. Along every related curve in the domain, the encoded parameters cover the
steps near zero, and the answer's value is admissible at the origin. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Rules.Normalize.NormalizeMass.ofEncodedAnswer
    {domain : Env base context → Prop} (encoding : Exact.Encoded.Encoding source environment)
    (answer : Exact.Encoded.MassAnswer source environment code encoding)
    (weights : Exact.Mass.UnnormalizedMass interpretation.kernel)
    (covered : AlongRelated (side := side) context domain fun curve _ =>
      NearZeroOn side fun step => ∃ parameter, encoding.encode parameter = curve step)
    (admissible : AlongRelated (side := side) context domain fun curve _ =>
      Dual.Admissibility.Admissible side answer.exhibit.value answer.exhibit.executable
        (curve zero)) : Normalize.NormalizeMass interpretation domain side where
  weights := weights
  mass := Dual.Core.dualValue (ch% toReal answer.exhibit.value)
  pure := massAnswer_pure answer
  related := fun curve dualInput related inside =>
    massAnswer_related answer weights related (covered curve dualInput related inside)
      (admissible curve dualInput related inside)

/-- The registered route for normalize's obligation, at the default priority.
It reads the mass from an exact mass answer at the identity encoding, which
covers every curve. Its premises are the answer, the source's normalizability,
and the answer value's admissibility along the domain. -/
@[conversion, trust_claim] noncomputable def
    _root_.RePPL.Inference.ADEV.Rules.Normalize.NormalizeMass.ofAnswer {domain : Env base context → Prop}
    (answer : Exact.Encoded.MassAnswer environment.space environment code
      (Exact.Encoded.Encoding.closed environment))
    (normalizable : ∀ input, Measure.IsNormalizable (interpretation.kernel input))
    (admissible : AlongRelated (side := side) context domain fun curve _ =>
      Dual.Admissibility.Admissible side answer.exhibit.value answer.exhibit.executable
        (curve zero)) : Normalize.NormalizeMass interpretation domain side :=
  .ofEncodedAnswer (Exact.Encoded.Encoding.closed environment) answer
    (.ofAnswer answer interpretation normalizable)
    (fun curve _ _ _ => NearZeroOn.of_forall fun step => ⟨curve step, rfl⟩) admissible

section Law

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types

/-- A law-level exact mass answer at the identity encoding gives an
`UnnormalizedMassAt` wherever the source kernel is normalizable. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.ADEV.Rules.UnnormalizedMassAt.ofAnswer
    {context : Ctx} {ty : Ty} {code : Code context .sfin ty}
    (answer : Exact.Law.Continuous.Law.IntegralAnswer
      (Hom.identity (Ch.Meaning.Space.Types.environment context)) code
      (fun _ => ENNReal.one))
    (safe : Safe code Measure.Set.univ)
    (normalizable : ∀ input, Measure.IsNormalizable (Code.kernelAt code safe input)) :
    Rules.UnnormalizedMassAt (Code.kernelAt code safe) where
  mass := fun input => answer.exhibit.eval input
  total := fun input =>
    (Exact.Law.Continuous.Law.IntegralAnswer.mass answer safe input).symm
  positive := fun input vanishes =>
    (normalizable input).nonzero
      ((Exact.Law.Continuous.Law.IntegralAnswer.mass answer safe input).symm.trans
        (congrArg ENNReal.finite vanishes))

/-- The registered law-level route for normalize's mass obligation at arbitrary
QBS context and result type. -/
@[conversion, trust_claim] noncomputable def
    _root_.RePPL.Inference.ADEV.Rules.NormalizeMassAt.ofAnswer
    {context : Ctx} {ty : Ty} {code : Code context .sfin ty} {safe : Safe code Measure.Set.univ}
    {domain : (Ch.Meaning.Space.Types.environment context).Carrier → Prop} {side : Side}
    (answer : Exact.Law.Continuous.Law.IntegralAnswer
      (Hom.identity (Ch.Meaning.Space.Types.environment context)) code
      (fun _ => ENNReal.one))
    (normalizable : ∀ input, Measure.IsNormalizable (Code.kernelAt code safe input))
    (admissible : Rules.AlongRelatedAt (side := side) context domain fun curve _ =>
      Rules.AdmissibleAt side answer.exhibit.value answer.exhibit.executable (curve zero)) :
    Rules.NormalizeMassAt safe domain side where
  weights := Rules.UnnormalizedMassAt.ofAnswer answer safe normalizable
  mass := Dual.Core.dualValue (ch% toReal answer.exhibit.value)
  pure := Dual.Core.dualValue_pure answer.exhibit.executable
  related := fun curve dualInput related inside => by
    have valRel := Rules.meaning_outcomeRelated (side := side)
      (Phrase.widen (Domain.le_all .nonneg) answer.exhibit.value) answer.exhibit.executable related
      (admissible curve dualInput related inside)
    have eqCurve : (fun step => Safe.Meaning.meaning
          (Phrase.widen (Domain.le_all .nonneg) answer.exhibit.value)
          (Safe.of_pure (phrase := Phrase.widen (Domain.le_all .nonneg) answer.exhibit.value)
            answer.exhibit.executable Measure.Set.univ) (curve step)) =
        fun step => Carrier.Stock.Real.realLift (answer.exhibit.eval (curve step)).val := by
      funext step
      apply Subtype.ext
      rw [Safe.Values.unary_apply _ _ _ answer.exhibit.safe (curve step)]
      rfl
    rw [eqCurve] at valRel
    exact valRel

end Law

end RePPL.Inference.ADEV.Rules.MassAnswer
