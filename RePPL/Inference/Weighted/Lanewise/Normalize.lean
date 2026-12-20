module

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Lanewise.Product
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Ch.Meaning.Safe.Normalize
public import RePPL.Inference.Weighted.Lanewise
public import RePPL.Ch.Meaning.Space.Tensor.Mass
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! # Normalizing a `vmap` lane by lane

The lanes of a `vmap` are independent, so the `vmap`'s mass is the product of
the lanes' masses, and dividing the product by it divides each lane by its own
mass. When every lane has positive finite mass, normalizing a `vmap` is the
`vmap` of the normalized body.

* `vmap_normalizeReady`: a body with positive finite mass at every input makes
  a `vmap` with positive finite mass at every input.
* `normalize_vmap` is the law: normalizing the product of the lanes is the
  product of the normalized lanes. Its pointwise form, at one input where every
  lane has positive finite mass, is `product_normalize_at`.
* `vmap_kernel_normalizable` and `normalize_vmap_kernel` state the same two
  facts at any safe readings of the programs, at one input: the promoted
  projection `promote (normalizeOk (vmap values body))` has the kernel of
  `vmap values (promote (normalizeOk body))`.
  `normalize_vmap_delivers` states the law at the interpretation built from
  the lanes', and the rule reads its delivered kernel from these.
* `vmapNormalize` is the rule as an answer. A sampler for the normalized body,
  asked at `vmapEncode`, gives a sampler for the normalized `vmap`, whose
  exhibit maps the body's sampler over the lanes. The exhibit stays a `vmap`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Lanewise.Normalize

open Density.Lanewise

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Exact.Plan

/-! ### The law -/

section Law

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- Lanes with positive finite mass at every input make a `vmap` with positive
finite mass at every input. -/
@[trust_claim] theorem vmap_normalizeReady (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {body : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space .sfin}
    (ready : ∀ input, Measure.IsNormalizable (body.kernel input)) :
    ∀ input,
      Measure.IsNormalizable
        ((GradedKernel.product shape
            (Product.lanes argumentType values valuesMeasurable body)).kernel
          input) :=
  fun input =>
    Product.product_normalizable_at shape (Product.lanes argumentType values valuesMeasurable body)
      input fun index => ready (values.eval base pure input index, input)

/-- Normalizing the independent product agrees with the product of normalized
lanes. The body and its normalization are arbitrary graded kernels. -/
@[trust_claim] theorem normalize_vmap (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space .sfin)
    (normalized : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space
      .prob)
    (ready : ∀ input, Measure.IsNormalizable (body.kernel input))
    (normalizes : ∀ input,
      normalized.kernel input = Measure.normalize (body.kernel input) (ready input))
    (input : Env base context) :
    Measure.normalize
        ((GradedKernel.product shape
            (Product.lanes argumentType values valuesMeasurable body)).kernel
          input)
        (vmap_normalizeReady argumentType valuesMeasurable ready input) =
      (GradedKernel.product shape
          (Product.lanes argumentType values valuesMeasurable normalized)).kernel
        input :=
  Product.product_normalize_at shape (Product.lanes argumentType values valuesMeasurable body)
    (Product.lanes argumentType values valuesMeasurable normalized) input
    (fun index => ready (values.eval base pure input index, input))
    (fun index => normalizes (values.eval base pure input index, input)) _

end Law

/-! ### The law at a first-order interpretation -/

section FirstOrderLaw

open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe.FirstOrder hiding FirstOrderInterpretation
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- Lanes with positive finite mass at one input make a `vmap` with positive
finite mass there, at any safe readings of the two programs. -/
@[trust_claim] theorem vmap_kernel_normalizable (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values) {grade : Grade}
    {body : Code (argument :: context) grade ty}
    (mapped : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (input : Env base context)
    (ready : ∀ index,
      Measure.IsNormalizable (bodyMeaning.kernel (values.eval base pure input index, input))) :
    Measure.IsNormalizable (mapped.kernel input) := by
  rw [Product.vmap_kernel_lanes argumentType pure mapped bodyMeaning input]
  exact Product.product_normalizable_at shape _ input ready

/-- The normalize law at any safe readings: the promoted projection of the
`vmap` and the `vmap` of the body's promoted projection have one kernel at an
input where every lane has positive finite mass. -/
@[trust_claim] theorem normalize_vmap_kernel (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {body : (context, argument) ⊢ Measure ty}
    (normalized : FirstOrderInterpretation environment (.tensor shape result)
      (.promote (Code.normalizeOk (.vmap values body))))
    (mapped : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (.promote (Code.normalizeOk body))))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (laneMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      (.promote (Code.normalizeOk body)))
    (input : Env base context)
    (ready : ∀ index,
      Measure.IsNormalizable (bodyMeaning.kernel (values.eval base pure input index, input))) :
    normalized.kernel input = mapped.kernel input := by
  have source : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body) :=
    Product.vmapReading argumentType (FirstOrderInterpretation.vmap_values_safe mapped.safe)
      bodyMeaning
  have equal := Product.vmap_kernel_lanes argumentType pure source bodyMeaning input
  have sourceReady := vmap_kernel_normalizable argumentType pure source bodyMeaning input ready
  rw [FirstOrderInterpretation.kernel_promoteNormalizeOk_apply normalized source input sourceReady,
    Product.vmap_kernel_lanes argumentType pure mapped laneMeaning input]
  refine (Measure.normalize_congr equal sourceReady (equal ▸ sourceReady)).trans ?_
  exact Product.product_normalize_at shape _ _ input ready
    (fun index =>
      FirstOrderInterpretation.kernel_promoteNormalizeOk_apply laneMeaning bodyMeaning _
        (ready index))
    _

/-- The `vmap` of a delivered sampler, read from the sampler's safety, has the
promoted projection's kernel at an input where every lane has positive finite
mass and the sampler has the body's projected kernel at every lane. -/
@[trust_claim] theorem normalize_vmap_delivers (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    (valuesSafe : Meaning.Safe values Probability.Measure.Set.univ)
    {body : (context, argument) ⊢ Measure ty} {exhibit : (context, argument) ⊢ Prob ty}
    (exhibitMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result exhibit)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (laneMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      (.promote (Code.normalizeOk body)))
    (normalized : FirstOrderInterpretation environment (.tensor shape result)
      (.promote (Code.normalizeOk (.vmap values body))))
    (input : Env base context)
    (ready : ∀ index,
      Measure.IsNormalizable (bodyMeaning.kernel (values.eval base pure input index, input)))
    (equal : ∀ index,
      exhibitMeaning.kernel (values.eval base pure input index, input) =
        laneMeaning.kernel (values.eval base pure input index, input)) :
    (Product.vmapReading (environment := environment) argumentType valuesSafe exhibitMeaning).kernel
        input = normalized.kernel input :=
  (Product.vmap_kernel_congr argumentType pure _
      (Product.vmapReading argumentType valuesSafe laneMeaning) exhibitMeaning laneMeaning input
      equal).trans
    (normalize_vmap_kernel argumentType pure normalized
      (Product.vmapReading argumentType valuesSafe laneMeaning) bodyMeaning laneMeaning input
      ready).symm

end FirstOrderLaw

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The normalize rule as an answer: a sampler for the normalized body at every
parameter and lane gives a sampler for the normalized `vmap`, which maps the
body's sampler over the lanes. -/
@[macro_inline, trust_claim] def vmapNormalize {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {body : (context, argument) ⊢ Measure ty}
    (normalized : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) result (.promote (Code.normalizeOk body)))
    (lane : Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt
        (Exact.Encoded.lawEncoding
          (vmapEncode_measurable argumentType valuesMeasurable measurable)) ty)
      (.promote (Code.normalizeOk body))) :
    Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt (Exact.Encoded.lawEncoding measurable)
        (.tensor shape ty))
      (.promote (Code.normalizeOk (.vmap values body))) where
  exhibit :=
    let sampler : Code (argument :: context) .prob ty := lane.exhibit
    let program : Code context .prob (.tensor shape ty) := ch% vmap values fun entry => sampler
    program
  holds := by
    refine (Exact.Sampler.Law.toLaw (e := environment) (o := FirstOrder.tensor shape result)
      (encode := encode) (measurable := measurable) ⟨_, ?_⟩).holds
    let lane := Exact.Sampler.Law.toKernel result lane
    obtain ⟨same, _⟩ := lane.satisfaction
    obtain ⟨exhibitInterpretation, exhibitLaw⟩ := lane.realization
    have normalizedLaw := law_target_reading lane normalized
    let bodyInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons argumentType environment) result body :=
      ⟨Meaning.Safe.normalizeTotal_body
          (Meaning.Safe.bind_source (Meaning.Safe.promote_body normalized.safe))⟩
    let source : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.tensor shape result)
        (.vmap values body) := .vmap argumentType valuesPure bodyInterpretation
    let interpretation := source.promoteNormalizeOk fun point =>
      vmap_kernel_normalizable argumentType valuesPure source bodyInterpretation point fun _ =>
        normalized.promoteNormalizeOk_ready bodyInterpretation _
    apply law_view_of interpretation
    refine ⟨interpretation.kernel.precomp encode measurable,
      ⟨rfl, fun parameter => interpretation.kernel_isProbability (encode parameter)⟩,
      ⟨.vmap argumentType valuesPure exhibitInterpretation, ?_⟩⟩
    have lanes := exhibitLaw.trans (same.trans normalizedLaw)
    refine Kernel.ext fun parameter => ?_
    have lifted : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
        (.tensor shape result) (.vmap values (.promote (Code.normalizeOk body))) :=
      .vmap argumentType valuesPure normalized
    have mapped :=
      Product.vmap_kernel_congr argumentType valuesPure
        (.vmap argumentType valuesPure exhibitInterpretation) lifted exhibitInterpretation
        normalized (encode parameter) fun index =>
          congrArg (fun kernel => Kernel.toFun kernel (parameter, index)) lanes
    have swap :=
      normalize_vmap_kernel argumentType valuesPure interpretation lifted bodyInterpretation
        normalized (encode parameter) fun _ =>
          normalized.promoteNormalizeOk_ready bodyInterpretation _
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    exact mapped.trans swap.symm

end Answer

section LawQBS

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning (Safe)

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

private theorem fold_ennreal_normalizable :
    (indices : List (Shape.Index shape)) → (masses : Shape.Index shape → ENNReal) →
      (∀ index, ENNReal.Finite (masses index) ∧ masses index ≠ ENNReal.zero) →
      ENNReal.Finite (indices.foldr (fun index acc => ENNReal.mul (masses index) acc) ENNReal.one) ∧
        indices.foldr (fun index acc => ENNReal.mul (masses index) acc) ENNReal.one ≠ ENNReal.zero
  | [], _, _ => ⟨True.intro, ENNReal.one_ne_zero⟩
  | head :: tail, masses, each => by
      obtain ⟨hFin, hNz⟩ := each head
      obtain ⟨tFin, tNz⟩ := fold_ennreal_normalizable tail masses each
      exact ⟨ENNReal.mul_finite hFin tFin, fun h => (ENNReal.mul_eq_zero_iff.mp h).elim hNz tNz⟩

/-- Lanes with positive finite mass at an environment make a `vmap` with
positive finite mass there, at any QBS context, argument type, and result type. -/
@[trust_claim] theorem vmap_normalizableAt {values : context ⊢ argument^shape}
    (valuesSafe : Safe values Set.univ) {body : Code (argument :: context) .sfin ty}
    (bodySafe : Safe body Set.univ) (input : (Types.environment context).Carrier)
    (ready : ∀ index,
      Measure.IsNormalizable
        (Meaning.Safe.Meaning.meaning body bodySafe
          (Meaning.Safe.Meaning.meaning values valuesSafe input index, input)).val) :
    Measure.IsNormalizable
      (Meaning.Safe.Meaning.meaning (.vmap values body)
        (Safe.vmap valuesSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe))
        input).val := by
  have targetSafe : Safe (.vmap values body) Set.univ :=
    Safe.vmap valuesSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  have hMass : (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input).val Set.univ =
      Shape.fold ENNReal.mul ENNReal.one (fun index =>
        SFinite.mass (Types.space ty)
          (Meaning.Safe.Meaning.meaning body bodySafe
            (Meaning.Safe.Meaning.meaning values valuesSafe input index, input))) := by
    change SFinite.mass (Types.space (.tensor shape ty))
      (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input) = _
    erw [Meaning.Safe.Values.vmap_apply values body targetSafe valuesSafe bodySafe input,
      SFinite.mass_map, Tensor.Laws.mass_product]
    rfl
  obtain ⟨hFin, hNz⟩ := fold_ennreal_normalizable (Shape.enumerate shape)
    (fun index => SFinite.mass (Types.space ty)
      (Meaning.Safe.Meaning.meaning body bodySafe
        (Meaning.Safe.Meaning.meaning values valuesSafe input index, input)))
    (fun index => ⟨(ready index).finite.univ_finite, (ready index).nonzero⟩)
  exact ⟨⟨hMass.symm ▸ hFin⟩, hMass.symm ▸ hNz⟩

/-- Normalizing a `vmap` commutes with `vmap` at the QBS law level (no
`FirstOrder` premises on context, argument, or result type). -/
@[trust_claim] theorem normalize_vmap_lawAt {values : context ⊢ argument^shape}
    (valuesSafe : Safe values Set.univ) {body : Code (argument :: context) .sfin ty}
    (bodySafe : Safe body Set.univ)
    (laneNormSafe : Safe (.promote (Code.normalizeOk body)) Set.univ)
    (vmapNormSafe : Safe (.promote (Code.normalizeOk (.vmap values body))) Set.univ)
    (mappedNormSafe : Safe (.vmap values (.promote (Code.normalizeOk body))) Set.univ)
    (input : (Types.environment context).Carrier) :
    Monad.Laws.embed .prob (Types.space (.tensor shape ty))
        (Meaning.Safe.Meaning.meaning (.promote (Code.normalizeOk (.vmap values body)))
          vmapNormSafe input) =
      Monad.Laws.embed .prob (Types.space (.tensor shape ty))
        (Meaning.Safe.Meaning.meaning (.vmap values (.promote (Code.normalizeOk body)))
          mappedNormSafe input) := by
  have targetSafe : Safe (.vmap values body) Set.univ :=
    Safe.vmap valuesSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  have laneReady : ∀ index,
      Measure.IsNormalizable
        (Meaning.Safe.Meaning.meaning body bodySafe
          (Meaning.Safe.Meaning.meaning values valuesSafe input index, input)).val :=
    fun index => Safe.promote_normalizeOk_ready laneNormSafe bodySafe _
  have vmapReady := vmap_normalizableAt valuesSafe bodySafe input laneReady
  let bodyFactor := Tensor.vmapFactor (grade := .sfin) (result := ty)
    (Meaning.Safe.Meaning.meaning values valuesSafe)
    (Meaning.Safe.Meaning.meaning body bodySafe)
  let normFactor := fun index =>
    Hom.comp (Monad.Laws.embed .prob (Types.space ty))
      (Tensor.vmapFactor (grade := .prob) (result := ty)
        (Meaning.Safe.Meaning.meaning values valuesSafe)
        (Meaning.Safe.Meaning.meaning (.promote (Code.normalizeOk body)) laneNormSafe) index)
  have eachScaled : ∀ index,
      bodyFactor index input =
        SFinite.scale (Types.space ty)
          (SFinite.mass (Types.space ty) (bodyFactor index input), normFactor index input) := by
    intro index
    apply SFinite.Law.ext
    rw [SFinite.scale_val]
    let laneInput := (Meaning.Safe.Meaning.meaning values valuesSafe input index, input)
    change (Meaning.Safe.Meaning.meaning body bodySafe laneInput).val =
      Measure.smul ((Meaning.Safe.Meaning.meaning body bodySafe laneInput).val Set.univ)
        (SFinite.ofProbability
          (Meaning.Safe.Meaning.meaning (.promote (Code.normalizeOk body)) laneNormSafe
            laneInput)).val
    rw [Safe.Normalize.promote_normalizeOk_apply body laneNormSafe bodySafe laneInput
      (laneReady index)]
    exact (Measure.smul_normalize _ (laneReady index)).symm
  have scaledProd :
      Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input =
        SFinite.scale (Types.space (.tensor shape ty))
          (SFinite.mass (Types.space (.tensor shape ty))
              (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input),
            Monad.Laws.embed .prob (Types.space (.tensor shape ty))
              (Meaning.Safe.Meaning.meaning (.vmap values (.promote (Code.normalizeOk body)))
                mappedNormSafe input)) := by
    erw [Meaning.Safe.Values.vmap_apply values body targetSafe valuesSafe bodySafe input,
      Meaning.Safe.Values.vmap_apply values (.promote (Code.normalizeOk body)) mappedNormSafe
        valuesSafe laneNormSafe input,
      Laws.embed_map .prob (Tensor.ofEntries shape ty), Laws.embed_product .prob shape,
      SFinite.mass_map, Tensor.Laws.mass_product,
      Tensor.Laws.product_scale shape bodyFactor normFactor
        (fun index => SFinite.mass (Types.space ty) (bodyFactor index input)) input eachScaled,
      SFinite.scale_natural]
  apply SFinite.Law.ext
  erw [Safe.Normalize.promote_normalizeOk_apply (.vmap values body) vmapNormSafe targetSafe input
      vmapReady]
  have scaledMeasure :
      (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input).val =
        Measure.smul
          ((Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input).val Set.univ)
          (Monad.Laws.embed .prob (Types.space (.tensor shape ty))
            (Meaning.Safe.Meaning.meaning (.vmap values (.promote (Code.normalizeOk body)))
              mappedNormSafe input)).val :=
    (congrArg (fun law => law.val) scaledProd).trans (SFinite.scale_val _ _)
  exact Measure.normalize_eq_of_smul_eq _ vmapReady _ scaledMeasure.symm

/-- Normalized sampling rule at `vmap` over any QBS encoding, argument type,
and result type (zero `FirstOrder` premises). -/
@[macro_inline, algorithm, trust_claim] def vmapNormalizeAt {X : Core.Law.QSpace}
    {encode : Hom X (Types.environment context)} {values : context ⊢ argument^shape}
    (valuesSafe : Safe values Set.univ := by safe)
    {body : Code (argument :: context) .sfin ty}
    (lane : Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt (Weighted.Lanewise.laneEncoding valuesSafe encode) ty)
      (.promote (Code.normalizeOk body))) :
    Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt encode (.tensor shape ty))
      (.promote (Code.normalizeOk (.vmap values body))) where
  exhibit :=
    let sampler := lane.exhibit
    ch% vmap values fun entry => sampler
  holds := by
    let sampler : Code (argument :: context) .prob ty := lane.exhibit
    obtain ⟨_, _, ⟨laneNormSafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := lane.holds
    have bodySafe : Safe body Set.univ :=
      Safe.normalizeTotal_body (Safe.bind_source (Safe.promote_body laneNormSafe))
    have targetSafe : Safe (.vmap values body) Set.univ :=
      Safe.vmap valuesSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have vmapNormSafe : Safe (.promote (Code.normalizeOk (.vmap values body))) Set.univ :=
      Safe.promote_normalizeOk targetSafe fun input =>
        vmap_normalizableAt valuesSafe bodySafe input fun _ =>
          Safe.promote_normalizeOk_ready laneNormSafe bodySafe _
    have mappedNormSafe : Safe (.vmap values (.promote (Code.normalizeOk body))) Set.univ :=
      Safe.vmap valuesSafe (Safe.safe_restrict _ (fun _ _ => trivial) laneNormSafe)
    have exhibitSafe : Safe (.vmap values sampler) Set.univ :=
      Safe.vmap valuesSafe (Safe.safe_restrict sampler (fun _ _ => trivial) samplerSafe)
    refine ⟨_, _, Core.Law.lawDenotation _ vmapNormSafe, fun x => ?_, ⟨exhibitSafe, rfl⟩⟩
    let input := encode x
    have lanes : ∀ index,
        Tensor.vmapFactor (grade := .prob) (result := ty)
            (Meaning.Safe.Meaning.meaning values valuesSafe)
            (Meaning.Safe.Meaning.meaning sampler samplerSafe) index input =
          Tensor.vmapFactor (grade := .prob) (result := ty)
            (Meaning.Safe.Meaning.meaning values valuesSafe)
            (Meaning.Safe.Meaning.meaning (.promote (Code.normalizeOk body)) laneNormSafe)
            index input := fun index =>
      SFinite.ofProbability_injective (satisfied (x, index))
    have hMap : Monad.Laws.embed .prob (Types.space (.tensor shape ty))
          (Meaning.Safe.Meaning.meaning (.vmap values sampler) exhibitSafe input) =
        Monad.Laws.embed .prob (Types.space (.tensor shape ty))
          (Meaning.Safe.Meaning.meaning (.vmap values (.promote (Code.normalizeOk body)))
            mappedNormSafe input) := by
      congr 1
      rw [Meaning.Safe.Values.vmap_apply values sampler exhibitSafe valuesSafe samplerSafe input,
        Meaning.Safe.Values.vmap_apply values (.promote (Code.normalizeOk body)) mappedNormSafe
          valuesSafe laneNormSafe input,
        Tensor.Laws.product_congr_at .prob shape _ _ lanes]
    exact hMap.trans
      (normalize_vmap_lawAt valuesSafe bodySafe laneNormSafe vmapNormSafe mappedNormSafe input).symm

end LawQBS

end RePPL.Inference.Weighted.Lanewise.Normalize
