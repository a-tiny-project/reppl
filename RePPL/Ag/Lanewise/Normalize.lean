import RePPL.Ag.Lanewise.Product
import RePPL.Ag.Continuous.Plan
import Trust.Claim

/-! # Normalizing a `vmap` lane by lane

The lanes of a `vmap` are independent, so the `vmap`'s mass is the product of
the lanes' masses, and dividing the product by it divides each lane by its own
mass. When every lane has positive finite mass, normalizing a `vmap` is the
`vmap` of the normalized body.

* `vmap_normalizeReady`: a body with positive finite mass at every input makes
  a `vmap` with positive finite mass at every input.
* `normalize_vmap` is the law: `normalize (vmap values body)` has the kernel of
  `vmap values (normalize body)`. Its pointwise form, at one input where every
  lane has positive finite mass, is `product_normalize_at`.
* `vmap_kernel_normalizable` and `normalize_vmap_kernel` state the same two
  facts at any first-order interpretations of the programs, at one input.
  `normalize_vmap_delivers` states the law at the interpretation built from
  the lanes', and the rule reads its delivered kernel from these.
* `vmapNormalize` is the rule as an answer. A sampler for the normalized body,
  asked at `vmapEncode`, gives a sampler for the normalized `vmap`, whose
  exhibit maps the body's sampler over the lanes. The exhibit stays a `vmap`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous

/-! ### The law -/

section Law

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- Lanes with positive finite mass at every input make a `vmap` with positive
finite mass at every input. -/
@[trust_claim] theorem vmap_normalizeReady (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {body : Meaning (FirstOrderContext.cons argumentType environment) result .sfin}
    (ready : body.NormalizeReady) :
    (Meaning.vmap argumentType values valuesMeasurable body).NormalizeReady := fun input =>
  product_normalizable_at shape (lanes argumentType values valuesMeasurable body) input
    fun index => ready (values.eval base pure input index, input)

/-- The normalize law: normalizing a `vmap` whose body has positive finite mass
everywhere is the `vmap` of the normalized body. -/
@[trust_claim] theorem normalize_vmap (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .sfin)
    (ready : body.NormalizeReady) :
    ((Meaning.vmap argumentType values valuesMeasurable body).normalize
        (vmap_normalizeReady argumentType valuesMeasurable ready)).kernel =
      (Meaning.vmap argumentType values valuesMeasurable (body.normalize ready)).kernel :=
  Kernel.ext fun input =>
    (Meaning.normalize_apply _ _ input).trans
      (product_normalize_at shape (lanes argumentType values valuesMeasurable body)
        (lanes argumentType values valuesMeasurable (body.normalize ready)) input
        (fun index => ready (values.eval base pure input index, input))
        (fun index => Meaning.normalize_apply body ready (values.eval base pure input index, input))
        _)

end Law

/-! ### The law at a first-order interpretation -/

section FirstOrderLaw

open RePPL.Ch.HigherOrder

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- Lanes with positive finite mass at one input make a `vmap` with positive
finite mass there, at any first-order interpretations of the two programs. -/
@[trust_claim] theorem vmap_kernel_normalizable (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values) {grade : Grade}
    {body : Code (argument :: context) grade ty}
    (mapped : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result body)
    (input : Env base context)
    (ready : ∀ index, Measure.IsNormalizable
      (bodyMeaning.kernel (values.eval base pure input index, input))) :
    Measure.IsNormalizable (mapped.kernel input) := by
  rw [vmap_kernel_lanes argumentType pure mapped bodyMeaning input]
  exact product_normalizable_at shape _ input ready

/-- The normalize law at any first-order interpretations: the normalized
`vmap` and the `vmap` of the normalized body have one kernel. -/
@[trust_claim] theorem normalize_vmap_kernel (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {body : (context, argument) ⊢ Measure ty}
    (normalized : FirstOrderInterpretation environment (.tensor shape result)
      (.normalize (.vmap values body)))
    (mapped : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (.normalize body)))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result body)
    (laneMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result (.normalize body))
    (input : Env base context) :
    normalized.kernel input = mapped.kernel input := by
  have source : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body) :=
    .vmap argumentType pure bodyMeaning
  have equal := vmap_kernel_lanes argumentType pure source bodyMeaning input
  have ready := FirstOrderInterpretation.kernel_normalizable normalized source input
  rw [FirstOrderInterpretation.kernel_normalize_apply normalized source input,
    vmap_kernel_lanes argumentType pure mapped laneMeaning input]
  refine (Measure.normalize_congr equal ready (equal ▸ ready)).trans ?_
  exact product_normalize_at shape _ _ input
    (fun index => FirstOrderInterpretation.kernel_normalizable laneMeaning bodyMeaning _)
    (fun index => FirstOrderInterpretation.kernel_normalize_apply laneMeaning bodyMeaning _) _

/-- The `vmap` of a delivered sampler, read first-order from the sampler's
reading, has the normalized `vmap`'s kernel at an input where the sampler has
the normalized body's kernel at every lane. The normalized `vmap` is read from
the body's reading, whose lanes are normalizable because the normalized body
is first-order. -/
@[trust_claim] theorem normalize_vmap_delivers (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {body : (context, argument) ⊢ Measure ty} {exhibit : (context, argument) ⊢ Prob ty}
    (exhibitMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result exhibit)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result body)
    (laneMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result (.normalize body))
    (input : Env base context)
    (equal : ∀ index, exhibitMeaning.kernel (values.eval base pure input index, input) =
      laneMeaning.kernel (values.eval base pure input index, input)) :
    (FirstOrderInterpretation.vmap (e := environment) argumentType pure exhibitMeaning).kernel input =
      (FirstOrderInterpretation.normalize
        (FirstOrderInterpretation.vmap (e := environment) argumentType pure bodyMeaning)
        fun point => vmap_kernel_normalizable argumentType pure _ bodyMeaning point fun _ =>
          FirstOrderInterpretation.kernel_normalizable laneMeaning bodyMeaning _).kernel input :=
  (vmap_kernel_congr argumentType pure _ (.vmap argumentType pure laneMeaning) exhibitMeaning laneMeaning
    input equal).trans
    (normalize_vmap_kernel argumentType pure _ (.vmap argumentType pure laneMeaning) bodyMeaning laneMeaning
      input).symm

end FirstOrderLaw

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The normalize rule as an answer: a sampler for the normalized body at every
parameter and lane gives a sampler for the normalized `vmap`, which maps the
body's sampler over the lanes. The lane answer's ledger is the rule's. -/
@[macro_inline, trust_claim] def vmapNormalize {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {body : (context, argument) ⊢ Measure ty}
    (normalized : Nonempty (Interpretation (FirstOrderContext.cons argumentType environment)
      result (.normalize body)))
    (lane : ChurchSampleAnswer (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment) result
      (vmapEncode values encode (pure := valuesPure))
      (vmapEncode_measurable argumentType valuesMeasurable measurable) (.normalize body)) :
    ChurchSampleAnswer source environment (.tensor shape result) encode measurable
      (.normalize (.vmap values body)) where
  exhibit := (.vmap values lane.exhibit : context ⊢ Prob (.tensor shape ty))
  ledger := lane.ledger
  holds := by
    obtain ⟨same, _⟩ := lane.satisfaction
    obtain ⟨exhibitInterpretation, exhibitLaw⟩ := lane.realization
    have normalizedLaw := (law_target lane (chosen normalized)).symm
    obtain ⟨bodyMeaning, bodyDerivation, ready, _⟩ := (chosen normalized).derivation
    let bodyInterpretation : Interpretation (FirstOrderContext.cons argumentType environment)
        result body := ⟨bodyMeaning, bodyDerivation⟩
    let interpretation := Interpretation.normalize
      (Interpretation.vmap argumentType valuesMeasurable bodyInterpretation)
      (vmap_normalizeReady argumentType valuesMeasurable ready)
    obtain ⟨law, denotes, viewed⟩ :=
      lawFamilyDenotation source environment (.tensor shape result) encode measurable interpretation
    refine ⟨law, ⟦interpretation⟧.precomp encode measurable, denotes,
      ⟨viewed.symm, fun parameter => ?_⟩,
      ⟨Interpretation.vmap argumentType valuesMeasurable exhibitInterpretation, ?_⟩⟩
    · rw [viewed, Kernel.precomp_apply]
      exact interpretation.probability (encode parameter)
    · have lanes := exhibitLaw.trans (same.trans normalizedLaw.symm)
      refine Kernel.ext fun parameter => ?_
      have lifted : HigherOrder.FirstOrderInterpretation environment (.tensor shape result)
          (.vmap values (.normalize body)) := .vmap argumentType valuesPure
          (.ofInterpretation (chosen normalized))
      have mapped := vmap_kernel_congr argumentType valuesPure
        (.ofInterpretation (Interpretation.vmap argumentType valuesMeasurable exhibitInterpretation))
        lifted (.ofInterpretation exhibitInterpretation) (.ofInterpretation (chosen normalized))
        (encode parameter) fun index => by
          rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
            HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
          exact congrArg (fun kernel => Kernel.toFun kernel (parameter, index)) lanes
      have swap := normalize_vmap_kernel argumentType valuesPure (.ofInterpretation interpretation)
        lifted (.ofInterpretation bodyInterpretation) (.ofInterpretation (chosen normalized))
        (encode parameter)
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at mapped swap
      rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact mapped.trans swap.symm

end Answer

end RePPL.Ag.Lanewise
