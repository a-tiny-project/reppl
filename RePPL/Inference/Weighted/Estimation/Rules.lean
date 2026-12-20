module

public import RePPL.Inference.Weighted.Estimation.Code
public import RePPL.Inference.Weighted.Estimation.Sample
public import RePPL.Ch.Meaning.Safe.Equations
import RePPL.Ch.Meaning.Safe.Tactic
public import Probability.Real.Extended.Multiplication
meta import Trust.Claim

@[expose] public section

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
their means, which is the bind's mass by `SFinite.mass_bind_constant`. Both
hold on a region (`productCode_mean_on`, `mass_bind_unit_on`): the source is
safe on the region and the body at the unit beside every environment of it,
and the proofs cite the regional bind and renaming laws. The global forms are
their corollaries on the whole space.
-/

namespace RePPL.Inference.Weighted.Estimation.Rules

open RePPL.Ch
open Probability Probability.QuasiBorel Probability.Real

/-! ## Coupled sampling -/

section Coupled

variable {X P A B Z : QuasiBorel.Space SFinite.realSource}

private theorem bindContext_mapProbability (joint : Hom X (Probability.object P))
    (project : Hom P B) (kernel : Hom (QuasiBorel.Space.product X B) (Probability.object Z)) :
    Probability.bindContext (Hom.comp (Probability.map project) joint) kernel =
      Probability.bindContext joint
        (Hom.comp kernel (QuasiBorel.Space.productMap (Hom.identity X) project)) :=
  Hom.ext fun point => by
    rw [Probability.bindContext_apply, Probability.bindContext_apply]
    exact (Probability.bind_map (joint point) project _).trans
      (congrArg (Probability.bind (joint point)) (Hom.ext fun _ => rfl))

private theorem bindContext_mapSFinite (joint : Hom X (Probability.object P)) (project : Hom P A)
    (kernel : Hom (QuasiBorel.Space.product X A) (SFinite.object Z)) :
    SFinite.bindContext
        (Hom.comp (SFinite.ofProbabilityHom A) (Hom.comp (Probability.map project) joint)) kernel =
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
    {e : Hom (QuasiBorel.Space.product X B)
      (Probability.object (Meaning.Space.Types.space (.real .nonneg)))}
    (correct : Mass.EstimatesMass
      (Hom.comp μ (QuasiBorel.Space.productMap (Hom.identity X) (Probability.Pairs.first related)))
      (Hom.comp e
        (QuasiBorel.Space.productMap (Hom.identity X) (Probability.Pairs.second related)))) :
    Mass.EstimatesMass (SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom A) draws) μ)
      (Probability.bindContext estimates e) := by
  have first :=
    (congrArg (fun law => SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom A) law) μ)
        coupling.first.symm).trans
      (bindContext_mapSFinite coupling.joint (Probability.Pairs.first related) μ)
  have second := (congrArg (fun law => Probability.bindContext law e) coupling.second.symm).trans
    (bindContext_mapProbability coupling.joint (Probability.Pairs.second related) e)
  exact first.symm ▸ second.symm ▸ Sample.estimatesMass_bindContext correct

end Coupled

variable {context : Syntax.Core.Ctx} {roles : Relation.Roles context}

/-- A related draw bound against a related integral: SAMPLE. -/
@[trust_claim] theorem _root_.RePPL.Inference.Weighted.Estimation.Relation.ERelated.sample {first : Syntax.Type.Ty}
    {bound : Relation.Role first}
    {source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space first))}
    {estimate : Hom (Meaning.Space.Types.environment (Relation.estimatorContext roles))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (Relation.estimatorType bound)))}
    {body : Hom (Meaning.Space.Types.environment (first :: context))
      (Meaning.Space.Monad.laws .sfin (Meaning.Space.Types.space .unit))}
    {bodyEstimate : Hom
      (Meaning.Space.Types.environment (Relation.estimatorContext (.cons bound roles)))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (.real .nonneg)))}
    (drawn : Relation.ERelated roles (.draw .prob bound) source estimate)
    (continued : Relation.ERelated (.cons bound roles) .integral body bodyEstimate) :
    Relation.ERelated roles .integral (Meaning.Space.Monad.Laws.sequence .prob .sfin source body)
      (Meaning.Space.Monad.Laws.sequence .prob .prob estimate bodyEstimate) := by
  obtain ⟨draws, same, ⟨outer⟩⟩ := drawn
  let kernel : Hom
      (QuasiBorel.Space.product (Relation.relatedEnvironments roles)
        (Meaning.Space.Types.space first))
      (SFinite.object (Meaning.Space.Types.space .unit)) :=
    Hom.comp body
      (Hom.comp (QuasiBorel.Space.swap _ _)
        (QuasiBorel.Space.productMap (Probability.Pairs.first _) (Hom.identity _)))
  let estimateKernel : Hom
      (QuasiBorel.Space.product (Relation.relatedEnvironments roles)
        (Meaning.Space.Types.space (Relation.estimatorType bound)))
      (Probability.object (Meaning.Space.Types.space (.real .nonneg))) :=
    Hom.comp bodyEstimate
      (Hom.comp (QuasiBorel.Space.swap _ _)
        (QuasiBorel.Space.productMap (Probability.Pairs.second _) (Hom.identity _)))
  have correct := estimatesMass_coupled outer (μ := kernel) (e := estimateKernel) fun point =>
    continued (Probability.Pairs.first _ point.2, Probability.Pairs.first _ point.1)
      (Probability.Pairs.second _ point.2, Probability.Pairs.second _ point.1)
      ⟨point.2.property, point.1.property⟩
  intro input image environment
  let pair : (Relation.relatedEnvironments roles).Carrier := ⟨(input, image), environment⟩
  have drawnSame : source input = draws pair := Meaning.Space.Monad.Laws.embed_injective .prob
    (Meaning.Space.Types.space first) (congrArg (fun morphism => morphism pair) same)
  have sourceSame : Meaning.Space.Monad.Laws.sequence .prob .sfin source body input =
      SFinite.bindContext (Hom.comp (SFinite.ofProbabilityHom _) draws) kernel pair := by
    rw [Meaning.Space.Monad.Laws.sequence_apply, SFinite.bindContext_apply]
    show SFinite.bind (SFinite.ofProbabilityHom (Meaning.Space.Types.space first) (source input))
        _ = SFinite.bind (SFinite.ofProbabilityHom (Meaning.Space.Types.space first) (draws pair)) _
    rw [drawnSame]
    rfl
  have estimateSame : Meaning.Space.Monad.Laws.sequence .prob .prob estimate bodyEstimate image =
      Probability.bindContext (Hom.comp estimate (Probability.Pairs.second _)) estimateKernel
        pair := by
    rw [Meaning.Space.Monad.Laws.sequence_apply, Probability.bindContext_apply]
    rfl
  show Measure.lintegral
      (Meaning.Space.Monad.Laws.sequence .prob .prob estimate bodyEstimate image).val.val
      ENNReal.finite =
    SFinite.mass (Meaning.Space.Types.space .unit)
      (Meaning.Space.Monad.Laws.sequence .prob .sfin source body input)
  rw [estimateSame, sourceSame]
  exact correct pair

/-! ## Means of products -/

/-- Finite weights are measurable as extended weights. -/
@[trust_claim] theorem finite_measurable :
    Measure.ENNRealMeasurable (Meaning.Space.Types.space (.real .nonneg)).toMeasurable
      ENNReal.finite :=
  SFinite.weight_measurable (Hom.ofMeasurable (Measure.MeasurableMap.comp
    (Probability.Measure.Real.finite_measurable) (Probability.Measure.MeasurableMap.identity _)))

/-- The mean of a Dirac estimate is its weight. -/
@[trust_claim] theorem mean_unit (weight : (Meaning.Space.Types.space (.real .nonneg)).Carrier) :
    Measure.lintegral (Probability.unit (Meaning.Space.Types.space (.real .nonneg)) weight).val.val
        ENNReal.finite = ENNReal.finite weight := by
  change Measure.lintegral (Measure.Measure.dirac (Meaning.Space.Types.space (.real .nonneg)).toMeasurable weight) ENNReal.finite = _
  rw [Measure.lintegral_dirac _ _ finite_measurable]

private theorem mean_bind {Y : QuasiBorel.Space SFinite.realSource} (law : Probability.Law Y)
    (kernel : Hom Y (Probability.object (Meaning.Space.Types.space (.real .nonneg)))) :
    Measure.lintegral (Probability.bind law kernel).val.val ENNReal.finite =
      Measure.lintegral (SFinite.ofProbability law).val fun point =>
        Measure.lintegral (kernel point).val.val ENNReal.finite := by
  rw [Sample.mean_eq_mass, SFinite.ofProbability_bind, SFinite.bind_assoc, SFinite.mass_bind]
  exact congrArg (Measure.lintegral _)
    (funext fun point => (Sample.mean_eq_mass (kernel point)).symm)

private theorem mean_bind_on {first : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code .prob first))
    (body : Syntax.Core.Phrase (first :: context) (.code .prob (.real .nonneg)))
    {region : Meaning.Safe.Region context}
    (safe : Meaning.Safe (Syntax.Core.Phrase.bind source body) region)
    (sourceSafe : Meaning.Safe source region) (bodySafe : Meaning.Safe body (region.extend first))
    (point : region.space.Carrier) :
    Measure.lintegral
        (Meaning.Safe.meaningOn (Syntax.Core.Phrase.bind source body) region safe point).val.val
        ENNReal.finite =
      Measure.lintegral
        (SFinite.ofProbability (Meaning.Safe.meaningOn source region sourceSafe point)).val
        fun value =>
          Measure.lintegral
            (Meaning.Safe.meaningOn body (region.extend first) bodySafe
              (region.extendMap first (value, point))).val.val
            ENNReal.finite :=
  (congrArg
      (fun law : Probability.Law (Meaning.Space.Types.space (.real .nonneg)) =>
        Measure.lintegral law.val.val ENNReal.finite)
      (Meaning.Safe.Meaning.bind_apply source body safe sourceSafe bodySafe point)).trans
    (by
      rw [Meaning.Space.Monad.Laws.sequence_apply]
      exact mean_bind _ _)

/-- The weight product's return reads the Dirac law at the product of the
two newest weights. -/
private theorem product_apply
    {region : Meaning.Safe.Region ((.real .nonneg) :: (.real .nonneg) :: context)}
    (safe : Meaning.Safe
      (Syntax.Core.Phrase.ret (.mul rfl (.var (.tail .head)) (.var .head)) : Syntax.Core.Code
        ((.real .nonneg) :: (.real .nonneg) :: context) .prob (.real .nonneg))
      region)
    (point : region.space.Carrier) :
    Meaning.Safe.meaningOn
        (Syntax.Core.Phrase.ret (.mul rfl (.var (.tail .head)) (.var .head)) : Syntax.Core.Code
          ((.real .nonneg) :: (.real .nonneg) :: context) .prob (.real .nonneg))
        region safe point =
      Probability.unit (Meaning.Space.Types.space (.real .nonneg))
        (NNReal.mul point.val.2.1 point.val.1) := by
  have valueSafe : Meaning.Safe
      (Syntax.Core.Phrase.mul rfl (.var (.tail .head)) (.var .head) : Syntax.Core.Phrase
        ((.real .nonneg) :: (.real .nonneg) :: context) (.val (.real .nonneg)))
      Measure.Set.univ := by safe
  rw [Meaning.Safe.ret_apply, Meaning.Safe.Meaning.meaningOn_eq_meaning _ valueSafe]
  simp (disch := safe) only [meaning_simps] <;> rfl

/-- A weakened point lies in the region its environment does. -/
private theorem weaken_maps (region : Meaning.Safe.Region context) :
    ∀ point : (region.extend (.real .nonneg)).space.Carrier,
      region (Meaning.Space.Renaming.renameEnvironment (source := context)
        (Syntax.Binding.Renaming.weaken (.real .nonneg)) point.val) :=
  fun point => (Meaning.Safe.Meaning.renameEnvironment_weaken point.val).symm ▸ point.property

/-- PRODUCT's program is safe on a region where its source is safe, with its
body safe at the unit beside every environment of the region. -/
@[trust_claim] theorem productCode_safe_on
    (source : Syntax.Core.Phrase context (.code .prob (.real .nonneg)))
    (body : Syntax.Core.Phrase (.unit :: context) (.code .prob (.real .nonneg)))
    {region : Meaning.Safe.Region context} (sourceSafe : Meaning.Safe source region)
    (bodySafe : Meaning.Safe body (region.extend .unit)) :
    Meaning.Safe (Code.productCode source body) region :=
  Meaning.Safe.Meaning.bind_safe _ _
    (Meaning.Safe.Meaning.bind_safe _ _ (Meaning.Safe.ret Meaning.Safe.unit) bodySafe)
    (Meaning.Safe.Meaning.bind_safe _ _
      (Meaning.Safe.renameOn source (Syntax.Binding.Renaming.weaken (.real .nonneg))
        (weaken_maps region) sourceSafe)
      (by safe : Meaning.Safe
        (Syntax.Core.Phrase.ret (.mul rfl (.var (.tail .head)) (.var .head)) : Syntax.Core.Code
          ((.real .nonneg) :: (.real .nonneg) :: context) .prob (.real .nonneg))
        ((region.extend (.real .nonneg)).extend (.real .nonneg))))

/-- On the given region the mean of `productCode` is the product of the means
of the two estimators, each evaluated at the unit argument. -/
@[trust_claim] theorem productCode_mean_on
    (source : Syntax.Core.Phrase context (.code .prob (.real .nonneg)))
    (body : Syntax.Core.Phrase (.unit :: context) (.code .prob (.real .nonneg)))
    {region : Meaning.Safe.Region context} (sourceSafe : Meaning.Safe source region)
    (bodySafe : Meaning.Safe body (region.extend .unit))
    (target : Meaning.Safe (Code.productCode source body) region) (point : region.space.Carrier) :
    Measure.lintegral
        (Meaning.Safe.meaningOn (Code.productCode source body) region target point).val.val
        ENNReal.finite =
      ENNReal.mul
        (Measure.lintegral (Meaning.Safe.meaningOn source region sourceSafe point).val.val
          ENNReal.finite)
        (Measure.lintegral
          (Meaning.Safe.meaningOn body (region.extend .unit) bodySafe
            (region.extendMap .unit ((), point))).val.val
          ENNReal.finite) := by
  have unitSafe : Meaning.Safe
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret Syntax.Core.Phrase.unit) body) region :=
    Meaning.Safe.Meaning.bind_safe _ _ (Meaning.Safe.ret Meaning.Safe.unit) bodySafe
  have unitBody : Meaning.Safe.meaningOn
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret Syntax.Core.Phrase.unit) body) region
        unitSafe point =
      Meaning.Safe.meaningOn body (region.extend .unit) bodySafe
        (region.extendMap .unit ((), point)) := by
    apply Meaning.Space.Monad.Laws.embed_injective .prob
    refine (Meaning.Safe.Meaning.bind_embed _ _ unitSafe (Meaning.Safe.ret Meaning.Safe.unit)
        bodySafe point).trans
      ?_
    rw [Meaning.Safe.ret_apply,
      Meaning.Safe.Meaning.meaningOn_eq_meaning Syntax.Core.Phrase.unit Meaning.Safe.unit,
      Meaning.Safe.Rules.unit_apply]
    change SFinite.bind (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space .unit) (Meaning.Space.Monad.Laws.unit .prob (Meaning.Space.Types.space .unit) ())) _ = _
    rw [Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    rfl
  let tail : Syntax.Core.Phrase ((.real .nonneg) :: context) (.code .prob (.real .nonneg)) := .bind
    (source.rename (Syntax.Binding.Renaming.weaken (.real .nonneg)))
    (.ret (.mul rfl (.var (.tail .head)) (.var .head)))
  have maps := weaken_maps region
  have weakened : Meaning.Safe (source.rename (Syntax.Binding.Renaming.weaken (.real .nonneg)))
      (region.extend (.real .nonneg)) :=
    Meaning.Safe.renameOn source (Syntax.Binding.Renaming.weaken (.real .nonneg)) maps sourceSafe
  have productSafe : Meaning.Safe
      (Syntax.Core.Phrase.ret (.mul rfl (.var (.tail .head)) (.var .head)) : Syntax.Core.Code
        ((.real .nonneg) :: (.real .nonneg) :: context) .prob (.real .nonneg))
      ((region.extend (.real .nonneg)).extend (.real .nonneg)) := by safe
  have tailSafe : Meaning.Safe tail (region.extend (.real .nonneg)) :=
    Meaning.Safe.Meaning.bind_safe _ _ weakened productSafe
  have product : ∀ weight : (Meaning.Space.Types.space (.real .nonneg)).Carrier,
      Measure.lintegral
          (Meaning.Safe.meaningOn tail (region.extend (.real .nonneg)) tailSafe
            (region.extendMap (.real .nonneg) (weight, point))).val.val
          ENNReal.finite =
        ENNReal.mul
          (Measure.lintegral (Meaning.Safe.meaningOn source region sourceSafe point).val.val
            ENNReal.finite)
          (ENNReal.finite weight) := by
    intro weight
    rw [mean_bind_on _ _ tailSafe weakened productSafe,
      Meaning.Safe.Meaning.rename_on source (Syntax.Binding.Renaming.weaken (.real .nonneg)) maps
        sourceSafe weakened,
      show (⟨Meaning.Space.Renaming.renameEnvironment (source := context)
            (Syntax.Binding.Renaming.weaken (.real .nonneg))
            (region.extendMap (.real .nonneg) (weight, point)).val,
          maps _⟩ : region.space.Carrier) = point
        from Subtype.ext (Meaning.Safe.Meaning.renameEnvironment_weaken _)]
    simp only [product_apply]
    refine (congrArg (Measure.lintegral _)
        (funext fun value =>
          (mean_unit _).trans (ENNReal.finite_mul_finite weight value).symm)).trans
      ?_
    exact (Measure.lintegral_smul _ (ENNReal.finite weight) finite_measurable).trans
      (ENNReal.mul_comm _ _)
  exact (mean_bind_on
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret Syntax.Core.Phrase.unit) body) tail target
      unitSafe tailSafe point).trans
    ((congrArg
        (fun law : Probability.Law (Meaning.Space.Types.space (.real .nonneg)) =>
          Measure.lintegral (SFinite.ofProbability law).val fun weight =>
            Measure.lintegral
              (Meaning.Safe.meaningOn tail (region.extend (.real .nonneg)) tailSafe
                (region.extendMap (.real .nonneg) (weight, point))).val.val
              ENNReal.finite)
        unitBody).trans
      ((congrArg (Measure.lintegral _) (funext product)).trans
        (Measure.lintegral_smul _ _ finite_measurable)))

/-- Apply the product rule for estimator means to programs safe everywhere. -/
@[trust_claim] theorem productCode_mean
    (source : Syntax.Core.Phrase context (.code .prob (.real .nonneg)))
    (body : Syntax.Core.Phrase (.unit :: context) (.code .prob (.real .nonneg)))
    (sourceSafe : Meaning.Safe source Measure.Set.univ)
    (bodySafe : Meaning.Safe body Measure.Set.univ)
    (target : Meaning.Safe (Code.productCode source body) Measure.Set.univ)
    (image : (Meaning.Space.Types.environment context).Carrier) :
    Measure.lintegral
        (Meaning.Safe.Meaning.meaning (Code.productCode source body) target image).val.val
        ENNReal.finite =
      ENNReal.mul
        (Measure.lintegral (Meaning.Safe.Meaning.meaning source sourceSafe image).val.val
          ENNReal.finite)
        (Measure.lintegral (Meaning.Safe.Meaning.meaning body bodySafe ((), image)).val.val
          ENNReal.finite) :=
  have extended : Meaning.Safe body
      (Meaning.Safe.Region.extend (Measure.Set.univ : Meaning.Safe.Region context) .unit) :=
    Meaning.Safe.safe_restrict body (fun _ _ => trivial) bodySafe
  by
    simp only [Meaning.Safe.Meaning.meaning_apply]
    refine (productCode_mean_on source body sourceSafe extended target ⟨image, trivial⟩).trans ?_
    simp only [Meaning.Safe.Meaning.meaningOn_eq_meaning body bodySafe extended,
      Meaning.Safe.Meaning.meaning_apply]
    rfl

/-- The source side of PRODUCT on a region: a body that reads only the unit
multiplies the masses. -/
@[trust_claim] theorem mass_bind_unit_on (source : Syntax.Core.Phrase context (.code .sfin .unit))
    (body : Syntax.Core.Phrase (.unit :: context) (.code .sfin .unit))
    {region : Meaning.Safe.Region context}
    (safe : Meaning.Safe (Syntax.Core.Phrase.bind source body) region)
    (sourceSafe : Meaning.Safe source region) (bodySafe : Meaning.Safe body (region.extend .unit))
    (point : region.space.Carrier) :
    SFinite.mass (Meaning.Space.Types.space .unit)
        (Meaning.Safe.meaningOn (Syntax.Core.Phrase.bind source body) region safe point) =
      ENNReal.mul
        (SFinite.mass (Meaning.Space.Types.space .unit)
          (Meaning.Safe.meaningOn source region sourceSafe point))
        (SFinite.mass (Meaning.Space.Types.space .unit)
          (Meaning.Safe.meaningOn body (region.extend .unit) bodySafe
            (region.extendMap .unit ((), point)))) := by
  have bound := Meaning.Safe.Meaning.bind_sfin_apply source body safe sourceSafe bodySafe point
  have constant : Hom.comp (Meaning.Safe.meaningOn body (region.extend .unit) bodySafe)
        (Hom.comp (region.extendMap .unit)
          (QuasiBorel.Space.pair (Hom.identity (Meaning.Space.Types.space .unit))
            (Hom.constant (Meaning.Space.Types.space .unit) region.space point))) =
      Hom.constant (Meaning.Space.Types.space .unit)
        (SFinite.object (Meaning.Space.Types.space .unit))
        (Meaning.Safe.meaningOn body (region.extend .unit) bodySafe
          (region.extendMap .unit ((), point))) := Hom.ext fun _ => rfl
  rw [constant] at bound
  exact (congrArg (fun law => SFinite.mass (Meaning.Space.Types.space .unit) law) bound).trans
    (SFinite.mass_bind_constant _ _)

/-- The source side of PRODUCT on programs safe everywhere. -/
@[trust_claim] theorem mass_bind_unit (source : Syntax.Core.Phrase context (.code .sfin .unit))
    (body : Syntax.Core.Phrase (.unit :: context) (.code .sfin .unit))
    (safe : Meaning.Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ)
    (sourceSafe : Meaning.Safe source Measure.Set.univ)
    (bodySafe : Meaning.Safe body Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    SFinite.mass (Meaning.Space.Types.space .unit)
        (Meaning.Safe.Meaning.meaning (Syntax.Core.Phrase.bind source body) safe input) =
      ENNReal.mul
        (SFinite.mass (Meaning.Space.Types.space .unit)
          (Meaning.Safe.Meaning.meaning source sourceSafe input))
        (SFinite.mass (Meaning.Space.Types.space .unit)
          (Meaning.Safe.Meaning.meaning body bodySafe ((), input))) :=
  have extended : Meaning.Safe body
      (Meaning.Safe.Region.extend (Measure.Set.univ : Meaning.Safe.Region context) .unit) :=
    Meaning.Safe.safe_restrict body (fun _ _ => trivial) bodySafe
  by
    simp only [Meaning.Safe.Meaning.meaning_apply]
    refine (mass_bind_unit_on source body safe sourceSafe extended ⟨input, trivial⟩).trans ?_
    simp only [Meaning.Safe.Meaning.meaningOn_eq_meaning body bodySafe extended,
      Meaning.Safe.Meaning.meaning_apply]
    rfl

end RePPL.Inference.Weighted.Estimation.Rules
