module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Weighted.Unit
public import RePPL.Inference.Exact.Integral.Kernel
public import RePPL.Inference.Exact.Normalized.Law
public import RePPL.Inference.Weighted.Law
public import Probability.QuasiBorel.SFinite.Weight
public import RePPL.Ch.Meaning.FirstOrder.Weight
meta import Trust.Claim

@[expose] public section

/-! # Derived requests at bind

An exact sampler is a weighted sampler at weight one (`sampleRequest_eq_graph`).
Attaching weight one to the bind of two exact samplers gives the weighted bind of
the two unit-weighted samplers (`weightedBind_unitWeight_kernel`), so the weighted
bind's law (`weightedBind_properlyWeighted`) holds at weight one. -/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Factor.Bind

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Requests Exact.Weighting Exact.Tools Exact.Encoded Weighted.Factor.Continuous Probability.Measure Probability.Real Probability.Inference
open RePPL.Inference.Weighted.Compose RePPL.Inference.Core RePPL.Inference.Exact.Blocks.ExactBlock RePPL.Inference.Weighted.Unit

/-! ### Exact samplers -/

section Exact

variable {context : Ctx} {environment : FirstOrderContext context} {current result : Ty}
  {currentType : FirstOrder current} {resultType : FirstOrder result}

/-- The weighted bind of two samplers at weight one draws the bind of the two
samplers at weight one: the two unit weights multiply to one. -/
@[trust_claim] theorem weightedBind_unitWeight_kernel {first : context ⊢ Prob current}
    {next : (context, current) ⊢ Prob result}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType first)
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) resultType next) :
    (weightedBindFirstOrder environment currentType resultType
        (weightedProgramFirstOrder firstMeaning (Weighted.Unit.unitDensity (result := currentType) environment)
          (Weighted.Unit.unitDensity_safe environment))
        (weightedProgramFirstOrder nextMeaning
          (Weighted.Unit.unitDensity (result := resultType) (FirstOrderContext.cons currentType environment))
          (Weighted.Unit.unitDensity_safe _))).kernel = unitWeight (firstMeaning.bind nextMeaning).kernel := by
  have one : NNReal.ofRat 1 (by decide) = NNReal.one := NNReal.ofRat_one
  apply Kernel.ext
  intro input
  rw [weightedBind_delivers environment currentType resultType
      (weightedProgramFirstOrder firstMeaning (Weighted.Unit.unitDensity environment) (Weighted.Unit.unitDensity_safe _))
      (weightedProgramFirstOrder nextMeaning
        (Weighted.Unit.unitDensity (FirstOrderContext.cons currentType environment)) (Weighted.Unit.unitDensity_safe _)),
    weightedProgram_delivers firstMeaning _ (Weighted.Unit.unitDensity_safe _), unitWeight_apply,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind firstMeaning nextMeaning]
  refine (Measure.bind_map _ _ _ _).trans (Eq.trans ?_ (Measure.map_bind _ _ _ _).symm)
  refine congrArg (Measure.bind _) (Kernel.ext fun value => ?_)
  rw [Kernel.precomp_apply, reweight_apply, sectionAt_apply,
    weightedProgram_delivers nextMeaning _ (Weighted.Unit.unitDensity_safe _), Kernel.map_apply,
    Kernel.precomp_apply]
  refine (Measure.map_comp _ _ _ _ _).trans
    (Measure.map_congr_function _ _ _ (funext fun draw => ?_))
  simp only [Weighted.Unit.unitDensity, ChurchValue.eval, phrase_eval]
  change (draw, NNReal.mul (NNReal.ofRat 1 (by decide)) (NNReal.ofRat 1 (by decide))) = (draw, NNReal.one)
  rw [one, NNReal.one_mul]

end Exact

/-! ### Normalized samplers -/

section Normalized

variable {params X Y : Type} {parameterSpace : Space params} {valueSpace : Space X}
  {resultSpace : Space Y}

/-- A prefix reweighted by the continuation's mass, bound through the
continuation's normalized sampler, is the prefix bound through the continuation.
Where the mass vanishes the sampler is unconstrained, and the reweighting gives
those values no mass. -/
@[trust_claim] theorem withMass_bind_normalized (prefixLaw : Measure valueSpace)
    (continuation sampler : Kernel valueSpace resultSpace) (mass : X → NNReal)
    (massMeasurable : ENNRealMeasurable valueSpace fun value => ENNReal.finite (mass value))
    (massLaw : ∀ value, continuation value Set.univ = ENNReal.finite (mass value))
    (samplerLaw : ∀ value (defined : Measure.IsNormalizable (continuation value)),
      sampler value = Measure.normalize (continuation value) defined) :
    (prefixLaw.withDensity fun value => ENNReal.finite (mass value)).bind sampler =
      prefixLaw.bind continuation := by
  apply Measure.ext
  intro set measurable
  rw [Measure.bind_apply _ _ measurable, Measure.bind_apply _ _ measurable,
    lintegral_withDensity _ massMeasurable (sampler.measurable measurable)]
  apply lintegral_congr
  intro value
  by_cases vanishing : mass value = NNReal.zero
  · have empty : continuation value set = ENNReal.zero := by
      refine ENNReal.le_antisymm ?_ (ENNReal.zero_le _)
      have bounded := (continuation value).mono (Set.subset_univ set)
      rwa [massLaw value, vanishing] at bounded
    rw [empty, vanishing]
    exact ENNReal.zero_mul _
  · have defined := Measure.IsNormalizable.of_finite_mass (massLaw value) vanishing
    have rebuilt := congrArg (fun law : Measure resultSpace => law set)
      (Measure.smul_normalize (continuation value) defined)
    simp only [Measure.smul_apply_measurable _ _ measurable, massLaw value] at rebuilt
    rw [samplerLaw value defined]
    exact rebuilt

/-- Reweighting by the continuation's mass keeps the total of the bind. -/
theorem withMass_total (prefixLaw : Measure valueSpace)
    (continuation : Kernel valueSpace resultSpace) (mass : X → NNReal)
    (massLaw : ∀ value, continuation value Set.univ = ENNReal.finite (mass value)) :
    (prefixLaw.withDensity fun value => ENNReal.finite (mass value)) Set.univ =
      prefixLaw.bind continuation Set.univ := by
  rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ,
    Measure.bind_apply _ _ (Space.univ _)]
  exact lintegral_congr _ fun value => (massLaw value).symm

/-- A normalized sampler for the prefix, bound through the continuation's
normalized sampler, normalizes the bind. Its premise about the prefix is a
normalized sampler for the prefix reweighted by the continuation's mass, read at
the bind's own normalizer. -/
@[trust_claim] theorem normalize_bind (prefixLaw : Measure valueSpace)
    (continuation sampler : Kernel valueSpace resultSpace) (mass : X → NNReal)
    (massMeasurable : ENNRealMeasurable valueSpace fun value => ENNReal.finite (mass value))
    (massLaw : ∀ value, continuation value Set.univ = ENNReal.finite (mass value))
    (samplerLaw : ∀ value (defined : Measure.IsNormalizable (continuation value)),
      sampler value = Measure.normalize (continuation value) defined)
    (prefixSampler : Measure valueSpace) (normalizer : NNReal)
    (prefixLawAt : (prefixLaw.withDensity fun value => ENNReal.finite (mass value)) Set.univ =
        ENNReal.finite normalizer →
      ∀ defined : Measure.IsNormalizable
          (prefixLaw.withDensity fun value => ENNReal.finite (mass value)),
        prefixSampler = Measure.normalize _ defined)
    (total : prefixLaw.bind continuation Set.univ = ENNReal.finite normalizer)
    (defined : Measure.IsNormalizable (prefixLaw.bind continuation)) :
    prefixSampler.bind sampler = Measure.normalize (prefixLaw.bind continuation) defined := by
  have prefixTotal := (withMass_total prefixLaw continuation mass massLaw).trans total
  have nonzero : normalizer ≠ NNReal.zero := fun zero =>
    defined.nonzero (total.trans (congrArg ENNReal.finite zero))
  have prefixDefined := Measure.IsNormalizable.of_finite_mass prefixTotal nonzero
  rw [prefixLawAt prefixTotal prefixDefined,
    Measure.normalize_eq_of_total_eq _ prefixDefined prefixTotal, Measure.smul_bind,
    withMass_bind_normalized prefixLaw continuation sampler mass massMeasurable massLaw samplerLaw,
    Measure.normalize_eq_of_total_eq _ defined total]

end Normalized

end RePPL.Inference.Weighted.Factor.Bind

namespace RePPL.Inference.Weighted.Factor.Bind.Templates

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Requests Exact.Weighting Exact.Tools Exact.Encoded Weighted.Factor.Continuous Probability.Measure Probability.Real Probability.Inference
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section NormalizedBindRule

variable {α : Type} {source : Space α} {context : Ctx} {first ty : Ty}
  {environment : FirstOrderContext context} {firstType : FirstOrder first} {result : FirstOrder ty}
  {left right : Grade} {program : Code context left first} {body : Code (first :: context) right ty}
  {encoding : Encoding source environment}

/-- A prefix reweighted by a mass over its draw, written as source: draw, score
the mass, and return the draw. -/
abbrev massWeighted (program : Code context left first)
    (mass : Val (first :: context) (.real .nonneg)) :
    Code context (Grade.join left (Grade.join .sfin .prob)) first :=
  ch% do
    let value ← program
    score mass
    pure value

/-- Scoring a pure mass and returning the draw is first-order. -/
theorem massScoreFirstOrder
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg)) :
    FirstOrderInterpretation (FirstOrderContext.cons firstType environment) firstType
      (.bind (.score mass.value) (.ret (.var (.tail .head)))) :=
  (FirstOrderInterpretation.score mass.evidence.pure).bind
    (FirstOrderInterpretation.ret firstType.total)

/-- The reweighted prefix is first-order when its prefix is. -/
theorem massWeightedFirstOrder
    (prefixMeaning : FirstOrderInterpretation environment firstType program)
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg)) :
    FirstOrderInterpretation environment firstType (massWeighted program mass.value) :=
  prefixMeaning.bind (massScoreFirstOrder (environment := environment) mass)

/-- A delivered mass read at a fixed input is measurable in the draw. -/
theorem massSection_measurable
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg))
    (input : Env base context) :
    MeasurableMap firstType.space (FirstOrder.real .nonneg).space fun value =>
      mass.eval (value, input) :=
  MeasurableMap.comp mass.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity firstType.space)
      (MeasurableMap.constant firstType.space environment.space input))

/-- Scoring the mass at a drawn value weights the point mass at that value. -/
theorem massScore_kernel
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg))
    (value : first.denote base) (input : Env base context) :
    (massScoreFirstOrder (environment := environment) mass).kernel (value, input) =
      Measure.smul (ENNReal.finite (mass.eval (value, input)))
        (Measure.dirac firstType.space value) := by
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.unit (FirstOrderContext.cons firstType environment))
      firstType (.ret (.var (.tail .head))) := FirstOrderInterpretation.ret firstType.total
  rw [FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit
      (massScoreFirstOrder (environment := environment) mass) returned,
    FirstOrderInterpretation.kernel_score_apply (FirstOrderInterpretation.score mass.evidence.pure)
      mass.evidence.pure,
    Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval
      (value := (.var (.tail .head) : Val (.unit :: first :: context) first)) firstType.total
      returned]
  simp only [phrase_eval, Var.get, ChurchValue.eval]

/-- The reweighted prefix's law is the prefix's law with the mass as density. -/
@[trust_claim] theorem massWeighted_kernel
    (prefixMeaning : FirstOrderInterpretation environment firstType program)
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg))
    (reading : FirstOrderInterpretation environment firstType (massWeighted program mass.value))
    (input : Env base context) :
    reading.kernel input = (prefixMeaning.kernel input).withDensity fun value =>
      ENNReal.finite (mass.eval (value, input)) := by
  have density : ENNRealMeasurable firstType.space fun value =>
    ENNReal.finite (mass.eval (value, input)) :=
    finite_weight_measurable ((massSection_measurable (environment := environment) mass input))
  apply Measure.ext
  intro set measurable
  refine (congrArg (fun law : Measure _ => law set)
      (FirstOrderInterpretation.kernel_bind prefixMeaning
        (massScoreFirstOrder (environment := environment) mass) input)).trans
    ?_
  rw [Measure.bind_apply _ _ measurable, apply_eq_lintegral_indicator _ measurable,
    lintegral_withDensity _ density
      (ENNRealMeasurable.indicator measurable (ENNRealMeasurable.constant _ _))]
  apply lintegral_congr
  intro value
  rw [Kernel.precomp_apply, massScore_kernel (environment := environment),
    Measure.smul_apply_measurable _ _ measurable, apply_eq_lintegral_indicator _ measurable,
    lintegral_dirac _ _ (ENNRealMeasurable.indicator measurable (ENNRealMeasurable.constant _ _))]

/-- The sampler of the bind: draw the prefix at the bind's normalizer, read the
continuation's mass at the draw, and draw the continuation at that mass. -/
def normalizedBindCode (mass : Val (first :: context) (.real .nonneg))
    (initial : Code ((.real .nonneg) :: context) .prob first)
    (next : Code ((.real .nonneg) :: first :: context) .prob ty) :
    Code ((.real .nonneg) :: context) .prob ty :=
  ch% do
    let firstValue ← initial
    let continuationMass ← pure (mass.rename (Renaming.lift (Renaming.weaken (.real .nonneg))))
    next.rename (Renaming.lift (Renaming.lift (Renaming.weaken (.real .nonneg))))

/-- The sampler's tail, after the prefix's draw, is first-order. -/
theorem normalizedBindTailFirstOrder
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg))
    {next : Code ((.real .nonneg) :: first :: context) .prob ty}
    (nextMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons firstType environment)) result
      next) :
    FirstOrderInterpretation
      (FirstOrderContext.cons firstType (FirstOrderContext.cons (.real .nonneg) environment)) result
      (.bind (.ret (mass.value.rename (Renaming.lift (Renaming.weaken (.real .nonneg)))))
        (next.rename (Renaming.lift (Renaming.lift (Renaming.weaken (.real .nonneg)))))) :=
  FirstOrderInterpretation.bind (a := (.real .nonneg))
    (FirstOrderInterpretation.ret ((Phrase.admitted_rename _ _).trans mass.evidence.pure))
    (nextMeaning.rename _
      (FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons firstType (FirstOrderContext.cons (.real .nonneg) environment))))

/-- The sampler's tail reads the continuation's sampler at the draw's mass. -/
theorem normalizedBindTail_kernel
    (mass : ChurchValue (FirstOrderContext.cons firstType environment) (.real .nonneg))
    {next : Code ((.real .nonneg) :: first :: context) .prob ty}
    (nextMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons firstType environment)) result
      next)
    (value : first.denote base) (normalizer : NNReal) (input : Env base context) :
    (normalizedBindTailFirstOrder (environment := environment) (firstType := firstType) mass
          nextMeaning).kernel
        (value, normalizer, input) =
      nextMeaning.kernel (mass.eval (value, input), value, input) := by
  refine (FirstOrderInterpretation.kernel_ret_bind (.real .nonneg)
      ((Phrase.admitted_rename _ _).trans mass.evidence.pure)
      (normalizedBindTailFirstOrder (environment := environment) (firstType := firstType) mass
        nextMeaning)
      (nextMeaning.rename (Renaming.lift (Renaming.lift (Renaming.weaken (.real .nonneg))))
        (FirstOrderContext.cons (.real .nonneg)
          (FirstOrderContext.cons firstType (FirstOrderContext.cons (.real .nonneg) environment))))
      (value, normalizer, input)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply _ nextMeaning]
  simp only [Phrase.eval_rename, JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]
  rfl

/-- The normalized-sampler rule at bind, read through source. The continuation's
mass answer supplies the reweighting, the prefix's request is the ordinary
normalized request at the reweighted prefix, and the continuation's sampler is
constrained only where the mass is nonzero. Nobody proves a normalized-bind
equation, and a zero-mass draw asks for no sampler law. -/
@[macro_inline, trust_claim] def normalizedBind
    (firstType : FirstOrder first := by first | assumption | first_order)
    (prefixMeaning : FirstOrderInterpretation environment firstType program := by
      exact FirstOrderInterpretation.ofBuildable _ _ _)
    (mass : Exact.Encoded.MassAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) body
      (Encoding.extend firstType (inner := encoding)))
    (next : Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer
      (Space.product source firstType.space) (FirstOrderContext.cons firstType environment)
      body (Encoding.extend firstType (inner := encoding)))
    (initial : Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer source environment
      (massWeighted program mass.exhibit.value) encoding)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer source environment
      (.bind program body) encoding where
  exhibit := normalizedBindCode mass.exhibit.value initial.exhibit next.exhibit
  holds := by
    refine (Exact.Blocks.ExactBlock.Law.toLaw (result := result) (encoding := encoding) ⟨_, ?_⟩).holds
    let next := Exact.Blocks.ExactBlock.Law.toKernel result next
    let initial := Exact.Blocks.ExactBlock.Law.toKernel firstType initial
    let mass := Exact.Integral.Kernel.massToKernel
      (e := FirstOrderContext.cons firstType environment) result mass
    let bodyMeaning := law_meaning mass
    let sourceMeaning := (prefixMeaning.bind bodyMeaning).rename (Renaming.weaken (.real .nonneg))
      (FirstOrderContext.cons (.real .nonneg) environment)
    obtain ⟨nextKernel, nextSat, nextMeaning, nextLaw⟩ :=
      law_holds_target (measurable := (Encoding.extend (.real .nonneg)
      (inner := Encoding.extend firstType (inner := encoding))).measurable) next
    rw [law_target_reading
        (measurable := (Encoding.extend (.real .nonneg)
          (inner := Encoding.extend firstType (inner := encoding))).measurable)
        next
        (bodyMeaning.rename (Renaming.weaken (.real .nonneg))
          (FirstOrderContext.cons (.real .nonneg)
            (FirstOrderContext.cons firstType environment)))] at nextSat
    subst nextLaw
    obtain ⟨initialKernel, initialSat, initialMeaning, initialLaw⟩ :=
      law_holds_target (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) initial
    let weighted := massWeightedFirstOrder prefixMeaning mass.exhibit
    rw [law_target_reading
        (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) initial
        (weighted.rename (Renaming.weaken (.real .nonneg))
          (FirstOrderContext.cons (.real .nonneg) environment))] at initialSat
    subst initialLaw
    let tail := normalizedBindTailFirstOrder (environment := environment) (firstType := firstType)
      mass.exhibit nextMeaning
    let delivered := initialMeaning.bind tail
    refine law_view_of
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) sourceMeaning
      ⟨delivered.kernel.precomp (Encoding.extend (.real .nonneg) (inner := encoding)).encode
          (Encoding.extend (.real .nonneg) (inner := encoding)).measurable,
        fun point total defined => ?_, ⟨delivered, rfl⟩⟩
    obtain ⟨parameter, normalizer⟩ := point
    let input := encoding.encode parameter
    let continuation : Kernel firstType.space result.space := bodyMeaning.kernel.precomp
      (fun value => (value, input))
      (Space.pair_measurable (MeasurableMap.identity firstType.space)
        (MeasurableMap.constant firstType.space environment.space input))
    have sourceLaw : sourceMeaning.kernel (normalizer, input) =
        (prefixMeaning.kernel input).bind continuation := by
      rw [FirstOrderInterpretation.kernel_rename_apply sourceMeaning
          (prefixMeaning.bind bodyMeaning),
        Renaming.eval_weaken, FirstOrderInterpretation.kernel_bind]
    change sourceMeaning.kernel (normalizer, input) Set.univ = ENNReal.finite normalizer at total
    change Measure.IsNormalizable (sourceMeaning.kernel (normalizer, input)) at defined
    change delivered.kernel (normalizer, input) =
      Measure.normalize (sourceMeaning.kernel (normalizer, input)) defined
    have massLaw : ∀ value,
        continuation value Set.univ = ENNReal.finite (mass.exhibit.eval (value, input)) := by
      intro value
      have integral := mass.satisfaction (parameter, value)
      rw [law_target_reading_apply mass bodyMeaning (parameter, value), lintegral_const,
        ENNReal.one_mul] at integral
      exact integral.trans (mass.realization (parameter, value)).symm
    have samplerLaw : ∀ value (normalizable : Measure.IsNormalizable (continuation value)),
        (tail.kernel.precomp (fun value => (value, normalizer, input))
              (Space.pair_measurable (MeasurableMap.identity firstType.space)
                (MeasurableMap.constant firstType.space
                  (FirstOrderContext.cons (.real .nonneg) environment).space (normalizer, input))))
            value = Measure.normalize (continuation value) normalizable := by
      intro value normalizable
      let weakened := bodyMeaning.rename (Renaming.weaken (.real .nonneg))
        (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons firstType environment))
      have weakenedLaw : weakened.kernel (mass.exhibit.eval (value, input), value, input) =
          continuation value := by
        rw [FirstOrderInterpretation.kernel_rename_apply weakened bodyMeaning, Renaming.eval_weaken]
        rfl
      rw [Kernel.precomp_apply,
        normalizedBindTail_kernel (environment := environment) (firstType := firstType)]
      refine (nextSat (((parameter, value), mass.exhibit.eval (value, input)))
          ((congrArg (fun law => law Set.univ) weakenedLaw).trans (massLaw value))
          (weakenedLaw ▸ normalizable)).trans
        ?_
      exact Measure.normalize_congr weakenedLaw _ _
    have prefixLaw :
        (weighted.rename (Renaming.weaken (.real .nonneg))
                (FirstOrderContext.cons (.real .nonneg) environment)).kernel
              (normalizer, input) =
            (prefixMeaning.kernel input).withDensity fun value =>
              ENNReal.finite (mass.exhibit.eval (value, input)) := by
      rw [FirstOrderInterpretation.kernel_rename_apply _ weighted, Renaming.eval_weaken]
      exact massWeighted_kernel prefixMeaning mass.exhibit weighted input
    have bound := normalize_bind (prefixMeaning.kernel input) continuation
      (tail.kernel.precomp (fun value => (value, normalizer, input))
        (Space.pair_measurable (MeasurableMap.identity firstType.space)
          (MeasurableMap.constant firstType.space
            (FirstOrderContext.cons (.real .nonneg) environment).space (normalizer, input))))
      (fun value => mass.exhibit.eval (value, input))
      (finite_weight_measurable
        ((massSection_measurable (environment := environment) mass.exhibit input)))
      massLaw samplerLaw (initialMeaning.kernel (normalizer, input)) normalizer
      (fun prefixTotal prefixDefined =>
        (initialSat (parameter, normalizer)
            ((congrArg (fun law => law Set.univ) prefixLaw).trans prefixTotal)
            (prefixLaw ▸ prefixDefined)).trans
          (Measure.normalize_congr prefixLaw _ _))
      ((congrArg (fun law => law Set.univ) sourceLaw).symm.trans total) (sourceLaw ▸ defined)
    exact (FirstOrderInterpretation.kernel_bind initialMeaning tail (normalizer, input)).trans
      (bound.trans (Measure.normalize_congr sourceLaw.symm _ _))

end NormalizedBindRule

section NormalizedBindLaw

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad

variable {context : Ctx} {first ty : Ty} {left right : Grade}

/-- The mass-reweighted prefix is safe everywhere at any QBS context and bound
type `first` (zero `FirstOrder` premises). -/
@[trust_claim] theorem massWeighted_safe {program : Code context left first}
    {mass : Val (first :: context) (.real .nonneg)}
    (programSafe : Safe program Set.univ) (massSafe : Safe mass Set.univ) :
    Safe (massWeighted program mass) Set.univ :=
  Safe.Meaning.bind_safe _ _ programSafe
    (Safe.Meaning.bind_safe _ _ (Safe.score massSafe) (Safe.ret (Safe.var (.tail .head))))

/-- In QBS semantics, `massWeighted program mass` reweights `program`'s law by
`mass` (zero `FirstOrder` premises). -/
@[trust_claim] theorem massWeighted_law {program : Code context left first}
    {mass : Val (first :: context) (.real .nonneg)}
    (programSafe : Safe program Set.univ) (massSafe : Safe mass Set.univ)
    (safe : Safe (massWeighted program mass) Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join left (Grade.join .sfin .prob)) (space first)
        (Safe.Meaning.meaning (massWeighted program mass) safe input) =
      SFinite.weight
        (Hom.comp finiteWeight
          (Hom.comp (Safe.Meaning.meaning mass massSafe)
            (QuasiBorel.Space.pair (Hom.identity (space first))
              (Hom.constant (space first) (environment context) input))))
        (Laws.embed left (space first) (Safe.Meaning.meaning program programSafe input)) := by
  have tailSafe : Safe (.bind (.score mass) (.ret (.var (.tail .head)))) Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.score massSafe) (Safe.ret (Safe.var (.tail .head)))
  unfold massWeighted
  rw [Safe.Meaning.bind_embed_everywhere program _ safe programSafe tailSafe input,
    SFinite.weight_apply]
  refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
  erw [Safe.Meaning.bind_embed_everywhere (.score mass) (.ret (.var (.tail .head))) tailSafe
      (Safe.score massSafe) (Safe.ret (Safe.var (.tail .head))) (value, input),
    Safe.Rules.score_apply mass (Safe.score massSafe) massSafe (value, input),
    Ch.Meaning.Space.Primitive.scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  let retVal : Val (.unit :: first :: context) first := .var (.tail .head)
  change SFinite.scale (space first)
      (ENNReal.finite (Safe.Meaning.meaning mass massSafe (value, input)),
        Laws.embed .prob (space first)
          (Safe.Meaning.meaning (.ret retVal) (Safe.ret (Safe.var (.tail .head)))
            ((), value, input))) =
    SFinite.scale (space first)
      (ENNReal.finite (Safe.Meaning.meaning mass massSafe (value, input)),
        SFinite.pure (space first) value)
  congr 1
  rw [Safe.Rules.ret_everywhere_of retVal (Safe.ret (Safe.var (.tail .head))) (Safe.var (.tail .head))
      ((), value, input),
    Ch.Meaning.Space.Laws.embed_unit,
    Safe.Values.var_apply (context := .unit :: first :: context) (.tail .head)
      (Safe.var (.tail .head)) ((), value, input)]
  rfl

/-- Normalized bind rule at arbitrary QBS encoding, bound type `first`, and
result type `ty` (zero `FirstOrder` premises). -/
@[macro_inline, trust_claim] def normalizedBindAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)}
    {program : Code context left first} {body : Code (first :: context) right ty}
    (mass : Exact.Law.Continuous.Law.IntegralAnswer
      (Weighted.Law.extendEncoding first encode) body (fun _ => ENNReal.one))
    (initial : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode first)
      ((massWeighted program mass.exhibit.value).weaken (.real .nonneg)))
    (next : Core.Law.LawAnswer
      (Exact.Normalized.Law.normalizedAt (Weighted.Law.extendEncoding first encode) ty)
      (body.weaken (.real .nonneg))) :
    Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      ((Code.bind program body).weaken (.real .nonneg)) where
  exhibit := normalizedBindCode mass.exhibit.value initial.exhibit next.exhibit
  holds := by
    let massScalar : Exact.Law.Continuous.Law.Scalar (first :: context) := mass.exhibit
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, massSat, massReal⟩ := mass.holds
    obtain ⟨_, _, ⟨weightedWeakSafe, rfl⟩, initialSat, ⟨initialSafe, rfl⟩⟩ := initial.holds
    obtain ⟨_, _, ⟨bodyWeakSafe, rfl⟩, nextSat, ⟨nextSafe, rfl⟩⟩ := next.holds
    have programSafe : Safe program Set.univ := by
      have hWeighted : Safe (massWeighted program massScalar.value) Set.univ := by
        have hSub := Safe.subst ((massWeighted program massScalar.value).weaken (.real .nonneg))
          (Substitution.single (Phrase.literal (.real .nonneg) ⟨0, by decide⟩))
          (fun {_} v => by cases v with | head => exact Safe.literal _ _ | tail inner => exact Safe.var inner)
          weightedWeakSafe
        have hId : ((massWeighted program massScalar.value).weaken (.real .nonneg)).subst
            (Substitution.single (Phrase.literal (.real .nonneg) ⟨0, by decide⟩)) =
            massWeighted program massScalar.value := by
          unfold Phrase.weaken
          rw [Phrase.subst_rename]
          exact Phrase.subst_id _
        exact hId ▸ hSub
      exact Safe.bind_source hWeighted
    have bindSafe : Safe (Code.bind program body) Set.univ := Safe.bind programSafe bodySafe
    have sourceSafe : Safe ((Code.bind program body).weaken (.real .nonneg)) Set.univ :=
      Safe.rename (Code.bind program body) (Renaming.weaken (.real .nonneg)) bindSafe
    let renMass : Renaming (first :: context) (first :: (.real .nonneg) :: context) :=
      Renaming.lift (Renaming.weaken (.real .nonneg))
    let renNext : Renaming ((.real .nonneg) :: first :: context)
        ((.real .nonneg) :: first :: (.real .nonneg) :: context) :=
      Renaming.lift (Renaming.lift (Renaming.weaken (.real .nonneg)))
    have massRenSafe : Safe (massScalar.value.rename renMass) Set.univ :=
      Safe.rename massScalar.value renMass massScalar.safe
    have nextRenSafe : Safe (next.exhibit.rename renNext) Set.univ :=
      Safe.rename next.exhibit renNext nextSafe
    have tailSafe : Safe (.bind (.ret (massScalar.value.rename renMass))
        (next.exhibit.rename renNext)) Set.univ :=
      Safe.bind (Safe.ret massRenSafe) nextRenSafe
    have exhibitSafe : Safe (normalizedBindCode massScalar.value initial.exhibit next.exhibit)
        Set.univ :=
      Safe.bind initialSafe tailSafe
    refine ⟨_, _, Core.Law.lawDenotation _ sourceSafe, ?_, ⟨exhibitSafe, rfl⟩⟩
    apply (Exact.Normalized.Law.sat_normalizedAt_iff_normalize encode ty _ _).mpr
    intro x normalizer total ready
    let input := encode x
    have hSource : Laws.embed (Grade.join left right) (space ty)
          (Safe.Meaning.meaning ((Code.bind program body).weaken (.real .nonneg)) sourceSafe
            (normalizer, input)) =
        SFinite.bind
          (Laws.embed left (space first) (Safe.Meaning.meaning program programSafe input))
          (Exact.Law.sectionLaw
            (Hom.comp (Laws.embed right (space ty)) (Safe.Meaning.meaning body bodySafe)) input) := by
      rw [Safe.Meaning.weaken (bound := .real .nonneg) (Code.bind program body) bindSafe sourceSafe
          normalizer input,
        Safe.Meaning.bind_embed_everywhere program body bindSafe programSafe bodySafe input]
      rfl
    have hInitSat := (Exact.Normalized.Law.sat_normalizedAt_iff_normalize encode first _ _).mp
      initialSat x normalizer
    have hNextSat := (Exact.Normalized.Law.sat_normalizedAt_iff_normalize
      (Weighted.Law.extendEncoding first encode) ty _ _).mp nextSat
    have hWeightedSafe : Safe (massWeighted program massScalar.value) Set.univ :=
      massWeighted_safe programSafe massScalar.safe
    have hPrefixLaw :
        (Hom.comp (Laws.embed (Grade.join left (Grade.join .sfin .prob)) (space first))
          (Safe.Meaning.meaning ((massWeighted program massScalar.value).weaken (.real .nonneg))
            weightedWeakSafe) (normalizer, encode x)).val =
        (Laws.embed left (space first) (Safe.Meaning.meaning program programSafe input)).val.withDensity
          (fun value => ENNReal.finite (massScalar.eval (value, input))) := by
      change (Laws.embed (Grade.join left (Grade.join .sfin .prob)) (space first)
          (Safe.Meaning.meaning ((massWeighted program massScalar.value).weaken (.real .nonneg))
            weightedWeakSafe (normalizer, input))).val = _
      rw [Safe.Meaning.weaken (bound := .real .nonneg) (massWeighted program massScalar.value)
          hWeightedSafe weightedWeakSafe normalizer input,
        massWeighted_law programSafe massScalar.safe hWeightedSafe input,
        SFinite.weight_val]
      rfl
    have hMassMeas : ENNRealMeasurable (space first).toMeasurable
        (fun value => ENNReal.finite (massScalar.eval (value, input))) :=
      SFinite.weight_measurable
        (Hom.comp finiteWeight
          (Hom.comp massScalar.eval
            (QuasiBorel.Space.pair (Hom.identity (space first))
              (Hom.constant (space first) (environment context) input))))
    have hMassAt : ∀ value,
        (SFinite.toKernel (Exact.Law.sectionLaw
          (Hom.comp (Laws.embed right (space ty)) (Safe.Meaning.meaning body bodySafe)) input)
          value) Set.univ =
        ENNReal.finite (massScalar.eval (value, input)) := by
      intro value
      have hm := (massSat (value, x)).trans (massReal (value, x)).symm
      rw [lintegral_const, ENNReal.one_mul] at hm
      exact hm
    let contKernel : Kernel (space first).toMeasurable (space ty).toMeasurable :=
      SFinite.toKernel (Exact.Law.sectionLaw
        (Hom.comp (Laws.embed right (space ty)) (Safe.Meaning.meaning body bodySafe)) input)
    let tailKernel : Kernel (space first).toMeasurable (space ty).toMeasurable :=
      SFinite.toKernel (Exact.Law.sectionLaw
        (Hom.comp (Laws.embed .prob (space ty)) (Safe.Meaning.meaning
          (.bind (.ret (massScalar.value.rename renMass)) (next.exhibit.rename renNext))
          tailSafe))
        (normalizer, input))
    have hTailLaw : ∀ value (defined : Measure.IsNormalizable (contKernel value)),
        tailKernel value = Measure.normalize (contKernel value) defined := by
      intro value defined
      let cMass := massScalar.eval (value, input)
      have hTailEval :
          Laws.embed .prob (space ty)
              (Safe.Meaning.meaning
                (.bind (.ret (massScalar.value.rename renMass)) (next.exhibit.rename renNext))
                tailSafe (value, normalizer, input)) =
            Laws.embed .prob (space ty)
              (Safe.Meaning.meaning next.exhibit nextSafe (cMass, value, input)) := by
        erw [Safe.Meaning.bind_embed_everywhere _ _ tailSafe (Safe.ret massRenSafe) nextRenSafe
            (value, normalizer, input),
          Safe.Rules.ret_everywhere_of _ (Safe.ret massRenSafe) massRenSafe
            (value, normalizer, input),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        have hM : Safe.Meaning.meaning (massScalar.value.rename renMass) massRenSafe
            (value, normalizer, input) = cMass :=
          Safe.Meaning.rename_at massScalar.value massScalar.safe renMass massRenSafe
            (value, normalizer, input) (value, input) (fun {_} v => by cases v <;> rfl)
        change Laws.embed .prob (space ty)
            (Safe.Meaning.meaning (next.exhibit.rename renNext) nextRenSafe
              (Safe.Meaning.meaning (massScalar.value.rename renMass) massRenSafe
                (value, normalizer, input), value, normalizer, input)) = _
        rw [hM]
        congr 1
        exact Safe.Meaning.rename_at next.exhibit nextSafe renNext nextRenSafe
          (cMass, value, normalizer, input) (cMass, value, input)
          (fun {_} v => by cases v with | head => rfl | tail v' => cases v' <;> rfl)
      have hBodyWeak :
          (Hom.comp (Laws.embed right (space ty))
              (Safe.Meaning.meaning (body.weaken (.real .nonneg)) bodyWeakSafe)
              (cMass, (value, encode x))).val =
            contKernel value := by
        change (Laws.embed right (space ty)
          (Safe.Meaning.meaning (body.weaken (.real .nonneg)) bodyWeakSafe
            (cMass, value, input))).val = _
        rw [Safe.Meaning.weaken (bound := .real .nonneg) body bodySafe bodyWeakSafe
          cMass (value, input)]
        rfl
      change (Laws.embed .prob (space ty)
          (Safe.Meaning.meaning
            (.bind (.ret (massScalar.value.rename renMass)) (next.exhibit.rename renNext))
            tailSafe (value, normalizer, input))).val = _
      rw [hTailEval]
      refine (hNextSat (value, x) cMass
          ((congrArg (fun m => m Set.univ) hBodyWeak).trans (hMassAt value))
          (hBodyWeak ▸ defined)).trans ?_
      exact Measure.normalize_congr hBodyWeak _ _
    have hSourceVal : (Hom.comp (Laws.embed (Grade.join left right) (space ty))
          (Safe.Meaning.meaning ((Code.bind program body).weaken (.real .nonneg)) sourceSafe)
          (normalizer, encode x)).val =
        (Laws.embed left (space first)
          (Safe.Meaning.meaning program programSafe input)).val.bind contKernel := by
      change (Laws.embed (Grade.join left right) (space ty)
        (Safe.Meaning.meaning ((Code.bind program body).weaken (.real .nonneg)) sourceSafe
          (normalizer, input))).val = _
      rw [hSource, SFinite.bind_val]
    have hExhibitVal : (Hom.comp (Laws.embed .prob (space ty))
          (Safe.Meaning.meaning (normalizedBindCode massScalar.value initial.exhibit next.exhibit)
            exhibitSafe) (normalizer, encode x)).val =
        (Laws.embed .prob (space first)
          (Safe.Meaning.meaning initial.exhibit initialSafe (normalizer, input))).val.bind
          tailKernel := by
      change (Laws.embed .prob (space ty)
        (Safe.Meaning.meaning (normalizedBindCode massScalar.value initial.exhibit next.exhibit)
          exhibitSafe (normalizer, input))).val = _
      unfold normalizedBindCode
      erw [Safe.Meaning.bind_embed_everywhere initial.exhibit _ exhibitSafe initialSafe tailSafe
          (normalizer, input), SFinite.bind_val]
      rfl
    have hBound := Bind.normalize_bind
      (Laws.embed left (space first) (Safe.Meaning.meaning program programSafe input)).val
      contKernel tailKernel (fun value => massScalar.eval (value, input))
      hMassMeas hMassAt hTailLaw
      (Laws.embed .prob (space first)
        (Safe.Meaning.meaning initial.exhibit initialSafe (normalizer, input))).val
      normalizer
      (fun prefixTotal prefixDefined =>
        (hInitSat ((congrArg (fun m => m Set.univ) hPrefixLaw).trans prefixTotal)
            (hPrefixLaw ▸ prefixDefined)).trans
          (Measure.normalize_congr hPrefixLaw _ _))
      ((congrArg (fun m => m Set.univ) hSourceVal).symm.trans total)
      (hSourceVal ▸ ready)
    rw [hExhibitVal]
    exact hBound.trans (Measure.normalize_congr hSourceVal.symm _ _)

end NormalizedBindLaw

end RePPL.Inference.Weighted.Factor.Bind.Templates
