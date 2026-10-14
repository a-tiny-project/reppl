import RePPL.Ch.HigherOrder.Estimation.Code
import RePPL.Ch.HigherOrder.Estimation.Sample
import RePPL.Ch.HigherOrder.Renaming
import Problib.Real.Extended.Multiplication
import Trust.Claim

set_option autoImplicit false

/-!
# The estimator's rules for integrals

Two rules carry an integral's estimator. SAMPLE (`ERelated.sample`) binds a
draw against an integral: the estimator samples the draw's estimator and runs
the body's estimator at the sample. A related draw is coupled with its
estimator by one family over the related environments, so the rule is the
generic `estimatesMass_bindContext` at the family's joint law
(`estimatesMass_coupled`).

PRODUCT (`productCode_mean`, `mass_bind_unit`) binds an integral against a
body that reads only the unit: the two estimators run once each,
independently, and the mean of the product of their draws is the product of
their means, which is the bind's mass by `SFinite.mass_bind_constant`.
-/

namespace RePPL.Ch.HigherOrder.Estimation

open Problib Problib.QuasiBorel Problib.Real

/-! ## Coupled sampling -/

section Coupled

variable {X P A B Z : QuasiBorel.Space SFinite.realSource}

private theorem bindContext_mapProbability (joint : Hom X (Probability.object P)) (project : Hom P B)
    (kernel : Hom (QuasiBorel.Space.product X B) (Probability.object Z)) :
    Probability.bindContext (Hom.comp (Probability.map project) joint) kernel =
      Probability.bindContext joint
        (Hom.comp kernel (QuasiBorel.Space.productMap (Hom.identity X) project)) :=
  Hom.ext fun point => by
    rw [Probability.bindContext_apply, Probability.bindContext_apply]
    exact (Probability.bind_map (joint point) project _).trans
      (congrArg (Probability.bind (joint point)) (Hom.ext fun _ => rfl))

private theorem bindContext_mapSFinite (joint : Hom X (Probability.object P)) (project : Hom P A)
    (kernel : Hom (QuasiBorel.Space.product X A) (SFinite.object Z)) :
    SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom A) (Hom.comp (Probability.map project) joint))
        kernel =
      SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom P) joint)
        (Hom.comp kernel (QuasiBorel.Space.productMap (Hom.identity X) project)) :=
  Hom.ext fun point => by
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    exact (congrArg (fun law => SFinite.bind law (QuasiBorel.Space.curry kernel point))
      (SFinite.ofProbability_map project (joint point))).trans
        ((SFinite.bind_map _ project _).trans (congrArg (SFinite.bind _) (Hom.ext fun _ => rfl)))

/-- SAMPLE over a coupling family: a continuation estimated at every related
pair of draws is estimated after sampling the coupled draws. -/
@[trust_claim] theorem estimatesMass_coupled {related : A.Carrier → B.Carrier → Prop}
    {draws : Hom X (Probability.object A)} {estimates : Hom X (Probability.object B)}
    (coupling : Probability.Coupling related draws estimates)
    {μ : Hom (QuasiBorel.Space.product X A) (SFinite.object Z)}
    {e : Hom (QuasiBorel.Space.product X B) (Probability.object (space .nnreal))}
    (correct : EstimatesMass
      (Hom.comp μ (QuasiBorel.Space.productMap (Hom.identity X) (Probability.Pairs.first related)))
      (Hom.comp e (QuasiBorel.Space.productMap (Hom.identity X) (Probability.Pairs.second related)))) :
    EstimatesMass (SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom A) draws) μ)
      (Probability.bindContext estimates e) := by
  have first := (congrArg (fun law => SFinite.bindContext
    (Hom.comp (SFinite.ofProbabilityHom A) law) μ) coupling.first.symm).trans
      (bindContext_mapSFinite coupling.joint (Probability.Pairs.first related) μ)
  have second := (congrArg (fun law => Probability.bindContext law e) coupling.second.symm).trans
    (bindContext_mapProbability coupling.joint (Probability.Pairs.second related) e)
  exact first.symm ▸ second.symm ▸ estimatesMass_bindContext correct

end Coupled

variable {context : Ctx} {roles : Roles context}

/-- A related draw bound against a related integral: SAMPLE. -/
@[trust_claim] theorem ERelated.sample {first : Ty} {bound : Role first}
    {source : Hom (environment context) (laws .prob (space first))}
    {estimate : Hom (environment (estimatorContext roles)) (laws .prob (space (estimatorType bound)))}
    {body : Hom (environment (first :: context)) (laws .sfin (space .unit))}
    {bodyEstimate : Hom (environment (estimatorContext (.cons bound roles))) (laws .prob (space .nnreal))}
    (drawn : ERelated roles (.draw .prob bound) source estimate)
    (continued : ERelated (.cons bound roles) .integral body bodyEstimate) :
    ERelated roles .integral (Laws.sequence .prob .sfin source body)
      (Laws.sequence .prob .prob estimate bodyEstimate) := by
  obtain ⟨draws, same, ⟨outer⟩⟩ := drawn
  let kernel : Hom (QuasiBorel.Space.product (relatedEnvironments roles) (space first))
      (SFinite.object (space .unit)) :=
    Hom.comp body (Hom.comp (QuasiBorel.Space.swap _ _)
      (QuasiBorel.Space.productMap (Probability.Pairs.first _) (Hom.identity _)))
  let estimateKernel : Hom (QuasiBorel.Space.product (relatedEnvironments roles)
      (space (estimatorType bound))) (Probability.object (space .nnreal)) :=
    Hom.comp bodyEstimate (Hom.comp (QuasiBorel.Space.swap _ _)
      (QuasiBorel.Space.productMap (Probability.Pairs.second _) (Hom.identity _)))
  have correct := estimatesMass_coupled outer (μ := kernel) (e := estimateKernel) fun point =>
    continued (Probability.Pairs.first _ point.2, Probability.Pairs.first _ point.1)
      (Probability.Pairs.second _ point.2, Probability.Pairs.second _ point.1)
      ⟨point.2.property, point.1.property⟩
  intro input image environment
  let pair : (relatedEnvironments roles).Carrier := ⟨(input, image), environment⟩
  have drawnSame : source input = draws pair :=
    Laws.embed_injective .prob (space first) (congrArg (fun morphism => morphism pair) same)
  have sourceSame : Laws.sequence .prob .sfin source body input =
      SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom _) draws) kernel pair := by
    rw [Laws.sequence_apply, SFinite.bindContext_apply]
    show SFinite.bind (SFinite.ofProbabilityHom (space first) (source input)) _ =
      SFinite.bind (SFinite.ofProbabilityHom (space first) (draws pair)) _
    rw [drawnSame]
    rfl
  have estimateSame : Laws.sequence .prob .prob estimate bodyEstimate image =
      Probability.bindContext (Hom.comp estimate (Probability.Pairs.second _)) estimateKernel pair := by
    rw [Laws.sequence_apply, Probability.bindContext_apply]
    rfl
  show Measure.lintegral (Laws.sequence .prob .prob estimate bodyEstimate image).val.val ENNReal.finite =
    SFinite.mass (space .unit) (Laws.sequence .prob .sfin source body input)
  rw [estimateSame, sourceSame]
  exact correct pair

/-! ## Means of products -/

/-- Finite weights are measurable as extended weights. -/
@[trust_claim] theorem finite_measurable :
    Measure.ENNRealMeasurable (space .nnreal).toMeasurable ENNReal.finite :=
  SFinite.weight_measurable
    (Hom.ofMeasurable (Measure.Space.comap_map ENNReal.finite Measure.ennrealBorel))

/-- The mean of a Dirac estimate is its weight. -/
@[trust_claim] theorem mean_unit (weight : (space .nnreal).Carrier) :
    Measure.lintegral (Probability.unit (space .nnreal) weight).val.val ENNReal.finite =
      ENNReal.finite weight := by
  change Measure.lintegral (Measure.Measure.dirac (space .nnreal).toMeasurable weight) ENNReal.finite = _
  rw [Measure.lintegral_dirac _ _ finite_measurable]

private theorem mean_bind {Y : QuasiBorel.Space SFinite.realSource} (law : Probability.Law Y)
    (kernel : Hom Y (Probability.object (space .nnreal))) :
    Measure.lintegral (Probability.bind law kernel).val.val ENNReal.finite =
      Measure.lintegral (SFinite.ofProbability law).val
        fun point => Measure.lintegral (kernel point).val.val ENNReal.finite := by
  rw [mean_eq_mass, SFinite.ofProbability_bind, SFinite.bind_assoc, SFinite.mass_bind]
  exact congrArg (Measure.lintegral _) (funext fun point => (mean_eq_mass (kernel point)).symm)

private theorem mean_interpret_bind {first : Ty} (source : Phrase context (.code .prob first))
    (body : Phrase (first :: context) (.code .prob .nnreal))
    (ready : Interpretable (Phrase.bind source body)) (image : (environment context).Carrier) :
    Measure.lintegral (interpret (Phrase.bind source body) ready image).val.val ENNReal.finite =
      Measure.lintegral (SFinite.ofProbability (interpret source (And.left ready) image)).val
        fun point =>
          Measure.lintegral (interpret body (And.right ready) (point, image)).val.val ENNReal.finite :=
  (congrArg (fun law : Probability.Law (space .nnreal) => Measure.lintegral law.val.val ENNReal.finite)
    (interpret_bind_apply source body ready image)).trans (mean_bind _ _)

private theorem interpret_weaken {bound : Ty} {judgment : Judgment} (phrase : Phrase context judgment)
    (ready : Interpretable phrase) (head : (space bound).Carrier)
    (image : (environment context).Carrier) :
    interpret (phrase.rename (Renaming.weaken bound)) (Interpretable.rename ready _) (head, image) =
      interpret phrase ready image :=
  interpret_rename_at phrase ready (target := bound :: context) _ _ (head, image) image fun _ => rfl

/-- PRODUCT: the estimator mean of `productCode` is the product of the two
estimators' means, each body read at the unit. -/
@[trust_claim] theorem productCode_mean (source : Phrase context (.code .prob .nnreal))
    (body : Phrase (.unit :: context) (.code .prob .nnreal)) (sourceReady : Interpretable source)
    (bodyReady : Interpretable body) (target : Interpretable (productCode source body))
    (image : (environment context).Carrier) :
    Measure.lintegral (interpret (productCode source body) target image).val.val ENNReal.finite =
      ENNReal.mul (Measure.lintegral (interpret source sourceReady image).val.val ENNReal.finite)
        (Measure.lintegral (interpret body bodyReady ((), image)).val.val ENNReal.finite) := by
  have unitBody : interpret (Phrase.bind (Phrase.ret Phrase.unit) body) (And.left target) image =
      interpret body bodyReady ((), image) :=
    (interpret_bind_apply _ _ _ image).trans (Probability.pure_bind _ _)
  let tail : Phrase (.nnreal :: context) (.code .prob .nnreal) :=
    .bind (source.rename (Renaming.weaken .nnreal))
      (.ret (.nnrealMul (.var (.tail .head)) (.var .head)))
  have product : ∀ weight : (space .nnreal).Carrier,
      Measure.lintegral (interpret tail (And.right target) (weight, image)).val.val ENNReal.finite =
        ENNReal.mul (Measure.lintegral (interpret source sourceReady image).val.val ENNReal.finite)
          (ENNReal.finite weight) := by
    intro weight
    rw [mean_interpret_bind, interpret_weaken source sourceReady weight image]
    refine (congrArg (Measure.lintegral _) (funext fun point =>
      (mean_unit _).trans (ENNReal.finite_mul_finite weight point).symm)).trans ?_
    exact (Measure.lintegral_smul _ (ENNReal.finite weight) finite_measurable).trans
      (ENNReal.mul_comm _ _)
  exact (mean_interpret_bind (Phrase.bind (Phrase.ret Phrase.unit) body) tail target image).trans
    ((congrArg (fun law : Probability.Law (space .nnreal) =>
      Measure.lintegral (SFinite.ofProbability law).val fun weight =>
        Measure.lintegral (interpret tail (And.right target) (weight, image)).val.val ENNReal.finite)
      unitBody).trans ((congrArg (Measure.lintegral _) (funext product)).trans
        (Measure.lintegral_smul _ _ finite_measurable)))

/-- The source side of PRODUCT: a body that reads only the unit multiplies
the masses. -/
@[trust_claim] theorem mass_bind_unit (source : Phrase context (.code .sfin .unit))
    (body : Phrase (.unit :: context) (.code .sfin .unit))
    (ready : Interpretable (Phrase.bind source body)) (input : (environment context).Carrier) :
    SFinite.mass (space .unit) (interpret (Phrase.bind source body) ready input) =
      ENNReal.mul (SFinite.mass (space .unit) (interpret source (And.left ready) input))
        (SFinite.mass (space .unit) (interpret body (And.right ready) ((), input))) := by
  have bound := interpret_bind_embed source body ready input
  have constant : Hom.comp (Laws.embed .sfin (space .unit))
      (Hom.comp (interpret body (And.right ready))
        (QuasiBorel.Space.pair (Hom.identity (space .unit))
          (Hom.constant (space .unit) (environment context) input))) =
      Hom.constant (space .unit) (SFinite.object (space .unit))
        (interpret body (And.right ready) ((), input)) :=
    Hom.ext fun _ => rfl
  rw [constant] at bound
  exact (congrArg (fun law => SFinite.mass (space .unit) law) bound).trans
    (SFinite.mass_bind_constant _ _)

end RePPL.Ch.HigherOrder.Estimation
