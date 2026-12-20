module

public import RePPL.Inference.ADEV.Rules.At
public import RePPL.Inference.ADEV.Built
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Plan

open Probability Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Space.Types

variable {side : Side}

/-- What the law-level ADEV fold builds at one computation against one law loss:
safety everywhere, the generated estimator program, and law soundness. -/
@[trust_claim] structure BuiltAt {context : Ctx} {grade : Grade} {ty : Ty}
    (program : Code context grade ty) (loss : Rules.LossAt context ty side) : Type where
  safe : Safe program Measure.Set.univ
  generated : Code.GeneratedAt context ty
  sound : Rules.SoundAt safe generated loss

namespace BuiltAt

/-- Read a law-level built node at first-order carriers. -/
@[trust_claim] def toBuilt {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty} {loss : Rules.Loss context result side}
    (built : BuiltAt program (Rules.LossAt.ofLoss (env := environment) loss)) :
    Built environment result program loss where
  interpretation := ⟨built.safe⟩
  generated := built.generated.toGenerated
  sound := built.sound.toSound

/-- Lift a first-order built node to the law level. -/
@[trust_claim] def ofBuilt {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context grade ty} {loss : Rules.Loss context result side}
    (built : Built environment result program loss) :
    BuiltAt program (Rules.LossAt.ofLoss (env := environment) loss) where
  safe := built.interpretation.safe
  generated := Code.GeneratedAt.ofGenerated built.generated
  sound := built.sound.toSoundAt

/-- Transport a law-level built node across a kernel equality holding on a
domain containing the loss's domain. -/
@[trust_claim] def ofRewrite {context : Ctx} {grade grade' : Grade} {ty : Ty}
    {code : Code context grade ty} {code' : Code context grade' ty}
    {loss : Rules.LossAt context ty side}
    {safe : Safe code Measure.Set.univ}
    {domain : (environment context).Carrier → Prop}
    (within : ∀ input, loss.domain input → domain input)
    (built : BuiltAt code' loss)
    (same : ∀ input, domain input →
      Code.kernelAt code safe input = Code.kernelAt code' built.safe input) :
    BuiltAt code loss where
  safe := safe
  generated := built.generated
  sound := Rules.SoundAt.transport_on within (fun input inside => (same input inside).symm)
    built.sound

end BuiltAt

/-- The law-level Bind-Deriv rule at arbitrary QBS context, bound type `first`,
and result type `ty`. -/
@[trust_claim] noncomputable def bindDerivRuleAt {context : Ctx} {first ty : Ty}
    {left right : Grade} {source : Code context left first}
    {continuation : Code (first :: context) right ty}
    {loss : Rules.LossAt context ty side}
    (later : BuiltAt continuation (loss.weaken first))
    (initial : BuiltAt source (Rules.LossAt.bind loss later.safe later.generated later.sound))
    (integrable : Rules.AlongRelatedAt (side := side) context loss.domain fun curve dualInput =>
      Rules.BindIntegrableAt initial.safe later.safe initial.generated later.generated
        loss.toLossDataAt curve dualInput side) :
    BuiltAt (.bind source continuation) loss where
  safe := Safe.Meaning.bind_safe source continuation initial.safe later.safe
  generated := Code.GeneratedAt.bind initial.generated later.generated
  sound := Rules.SoundAt.bind loss later.sound initial.sound integrable

/-- The law-level bind rule when the source is a pure return `.ret value`:
integrability follows directly from the continuation's soundness with no
envelope or first-order premise on the bound type `first`. -/
@[trust_claim] noncomputable def bindRetDerivRuleAt {context : Ctx} {first ty : Ty}
    {right : Grade} {value : context ⊢ first}
    {continuation : Code (first :: context) right ty}
    {loss : Rules.LossAt context ty side}
    (pure : Pure value)
    (admissible : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      Rules.AdmissibleAt side value pure (curve zero))
    (later : BuiltAt continuation (loss.weaken first)) :
    BuiltAt (.bind (.ret value) continuation) loss where
  safe := Safe.Meaning.bind_safe _ _ (Safe.ret (Safe.of_pure pure Measure.Set.univ)) later.safe
  generated := Code.GeneratedAt.bind (Code.GeneratedAt.ret value pure) later.generated
  sound := Rules.SoundAt.bindRet value pure loss admissible later.sound

end RePPL.Inference.ADEV.Plan
