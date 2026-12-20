module

public import RePPL.Inference.ADEV.Rules
meta import Trust.Claim

@[expose] public section

/-! Built ADEV nodes, transport laws, and the named bind derivative rule.

`Built` packages what an ADEV derivation delivers at one computation against one
loss: the source interpretation, the generated estimator program, and the proof
that the generated program is sound for the source. Keeping `Built`, the kernel
transport lemmas, and `bindDerivRule` below `RePPL.Inference.ADEV.Plan` lets
standalone derivative rules conclude `Built` without importing the fold itself. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Plan

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {side : Side}

/-- What the fold builds at one computation against one loss: the source
interpretation, the generated program, and its soundness. -/
structure Built {context : Ctx} {grade : Grade} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) (loss : Rules.Loss context result side) : Type where
  interpretation : FirstOrderInterpretation environment result program
  generated : Code.Generated environment result
  sound : Rules.Sound interpretation generated loss

/-- Soundness reads the source only along a related curve near its origin,
where the curve stays in the loss's domain. So it moves to a second source
whose law agrees with the first there. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.Sound.transport_near {context : Ctx}
    {grade grade' : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {code : Code context grade ty} {code' : Code context grade' ty}
    {source : FirstOrderInterpretation environment result code}
    {source' : FirstOrderInterpretation environment result code'}
    {generated : Code.Generated environment result} {loss : Rules.Loss context result side}
    (agree : Rules.AlongRelated (side := side) context loss.domain fun curve _ =>
      Dual.Relation.AgreeNear side (fun step => (source).kernel (curve step))
        (fun step => (source').kernel (curve step)))
    (sound : Rules.Sound source generated loss) : Rules.Sound source' generated loss := by
  intro curve dualInput related inside
  obtain ⟨objective, slope, near, derivative, estimates⟩ :=
    sound curve dualInput related inside
  refine ⟨objective, slope, ?_, derivative, estimates⟩
  obtain ⟨radius, positive, holds⟩ := NearZeroOn.and near (agree curve dualInput related inside)
  refine ⟨radius, positive, fun step small => ?_⟩
  have equal : (source).kernel (curve (side.along step)) =
      (source').kernel (curve (side.along step)) := (holds step small).2
  show HasRealIntegral ((source').kernel (curve (side.along step))) _ _
  rw [← equal]
  exact (holds step small).1

/-- Soundness moves between two sources whose laws agree on a domain that
contains the loss's. A rewrite that holds on that domain cuts through this. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.Sound.transport_on {context : Ctx}
    {grade grade' : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {code : Code context grade ty} {code' : Code context grade' ty}
    {source : FirstOrderInterpretation environment result code}
    {source' : FirstOrderInterpretation environment result code'}
    {generated : Code.Generated environment result} {loss : Rules.Loss context result side}
    {domain : Env base context → Prop} (within : ∀ input, loss.domain input → domain input)
    (same : ∀ input, domain input → (source).kernel input = (source').kernel input)
    (sound : Rules.Sound source generated loss) : Rules.Sound source' generated loss :=
  Rules.Sound.transport_near (fun _ _ _ inside =>
      let ⟨radius, positive, holds⟩ := inside
      ⟨radius, positive, fun step small => same _ (within _ (holds step small))⟩) sound

/-- Soundness moves between two sources with one kernel. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Rules.Sound.transport {context : Ctx}
    {grade grade' : Grade} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {code : Code context grade ty} {code' : Code context grade' ty}
    {source : FirstOrderInterpretation environment result code}
    {source' : FirstOrderInterpretation environment result code'}
    {generated : Code.Generated environment result} {loss : Rules.Loss context result side}
    (same : ∀ input, (source).kernel input = (source').kernel input)
    (sound : Rules.Sound source generated loss) : Rules.Sound source' generated loss :=
  Rules.Sound.transport_on (domain := fun _ => True) (fun _ _ => trivial)
    (fun input _ => same input) sound

/-- The Bind-Deriv rule: from a built continuation under the weakened loss, a
built prefix under the induced bind loss, and the interchange integrability
premise along related curves, deliver a built bind. -/
@[trust_claim] noncomputable def bindDerivRule {context : Ctx} {first ty : Ty}
    {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {loss : Rules.Loss context result side}
    (later : Built (FirstOrderContext.cons firstType environment) result continuation
      (loss.weaken first))
    (initial : Built environment firstType source
      (Rules.Loss.bind (environment := environment) (firstType := firstType) loss
        later.interpretation later.generated later.sound))
    (integrable : Rules.AlongRelated (side := side) context loss.domain fun curve dualInput =>
      Rules.BindIntegrable initial.interpretation later.interpretation
        initial.generated later.generated loss.toLossData curve dualInput side) :
    Built environment result (.bind source continuation) loss :=
  ⟨FirstOrderInterpretation.bind initial.interpretation later.interpretation,
    Code.Generated.bind initial.generated later.generated,
    Rules.Sound.bind loss later.sound initial.sound integrable⟩

end RePPL.Inference.ADEV.Plan
