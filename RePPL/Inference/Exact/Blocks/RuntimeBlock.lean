module
public import RePPL.Inference.Exact.Integral.Kernel
public import RePPL.Inference.Exact.Scalar
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.RuntimeTable
public import RePPL.Inference.Exact.Blocks.Normalized
public import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! Exact-block producers from a runtime table certificate. The certificate is
supplied by the model, with one uniform proof; producer search never calls the
finite evaluator. `runtimeBlock` shares preparation between both premises. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.RuntimeBlock

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Requests Exact.Encoded Probability.Measure Probability.Real
open Probability.Inference

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment}

/-- A supplied runtime certificate precedes computed finite reflection. -/
def runtimeMassRank : Core.Rules.PolicyRank := { category := .exact, value := 1500 }

/-- A supplied runtime certificate precedes computed finite samplers. -/
def runtimeSamplerRank : Core.Rules.PolicyRank := { category := .exactSampler, value := 1500 }

/-- The mass already computed alongside the runtime table. -/
def runtimeMassValue (certificate : RuntimeTable.Certificate environment result block encoding) :
    ChurchValue environment (.real .nonneg) where
  value := RuntimeTable.preparedMassCode certificate.preparation.value
  evidence :=
    have pure :=
      RuntimeTable.preparedMassCode_pure result.total certificate.preparation.evidence.pure
    ⟨pure, Meaning.Measurable.Evidence.valueMeasurable environment (.real .nonneg) _ pure⟩

/-- Exact total-mass rule (`Mass block`) from a `RuntimeTable.Certificate`:
reads the precomputed head total of the prepared runtime enumeration table as a
pure finite nonnegative λCh scalar.

Requires a `RuntimeTable.Certificate` in scope (certifying pure table
preparation and exact weighted-point-mass agreement with `block`'s law at every
encoded parameter, including zero-mass inputs).

Surface usage: registered for `derive` on `request z : Mass block` whenever a
runtime enumeration certificate is available, or applied via
`apply_rule runtimeMass`. -/
@[api rules, algorithm runtimeMassRank, trust_claim] def runtimeMass
    (certificate : RuntimeTable.Certificate environment result block encoding := by assumption) :
    _root_.RePPL.Inference.Exact.Encoded.MassAnswer parameters environment block encoding where
  exhibit := Exact.Law.Continuous.Law.Scalar.ofChurchValue (environment := environment) <|
    runtimeMassValue certificate
  holds := by
    refine (_root_.RePPL.Inference.Exact.Integral.Kernel.massToLaw (e := environment) (o := result)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    refine law_view_of certificate.sourceMeaning
      ⟨fun parameter =>
          lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter))
            (fun _ => ENNReal.one),
        fun _ => rfl, fun parameter => ?_⟩
    change ENNReal.finite ((RuntimeTable.preparedMassCode certificate.preparation.value).eval base _
      (encoding.encode parameter)) =
        lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter)) (fun _ => ENNReal.one)
    rw [RuntimeTable.preparedMassCode_eval result.total certificate.preparation.evidence.pure]
    change ENNReal.finite (RuntimeTable.preparedMass (Surface.Derived.ListLaw.denoteDecode base _
      (certificate.preparation.eval (encoding.encode parameter)))) =
      lintegral (certificate.sourceMeaning.kernel (encoding.encode parameter)) (fun _ => ENNReal.one)
    rw [certificate.realizes]
    rw [Surface.Derived.ListLaw.denoteDecode_encode base
        ((ty.product (.real .nonneg)).product (.real .nonneg)),
      RuntimeTable.preparedMass_prepare, lintegral_const, ENNReal.one_mul, certificate.tableLaw,
      RuntimeTable.measure_univ]

/-- Bind preparation once and sample from its table. This is also available as
a standalone normalized premise for clients that explicitly use `exactBlock`. -/
def runtimeSamplerCode (certificate : RuntimeTable.Certificate environment result block encoding) :
    Code ((.real .nonneg) :: context) .prob ty :=
  ch% normalizer ⊢ do
    let prepared := certificate.preparation.value
    RuntimeTable.samplerCode (certificate.fallback.value.weaken (.real .nonneg))

/-- The standalone sampler's reading. -/
theorem runtimeSamplerMeaning
    (certificate : RuntimeTable.Certificate environment result block encoding) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) environment) result
      (runtimeSamplerCode certificate) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (o := .list (.product (.product result (.real .nonneg)) (.real .nonneg)))
      ((Phrase.admitted_rename _ _).trans certificate.preparation.evidence.pure)).bind
    (RuntimeTable.samplerMeaning result (certificate.fallback.weaken (.real .nonneg)))

/-- Exact conditional normalized-sampler rule (`NormalizedSampler block`) from a
`RuntimeTable.Certificate`: prepares the weighted row table once and draws
proportionally to row weights using a uniform variate, returning the fallback
value when total mass is zero.

Requires a `RuntimeTable.Certificate` in scope, and discharges exact normalized
law equality at every encoded parameter where total mass is finite and nonzero.

Surface usage: selected by `derive` for `request s : NormalizedSampler block`
when a runtime enumeration certificate is present, or applied explicitly via
`apply_rule runtimeSampler` (including as a premise to `exactBlock`). -/
@[api rules, algorithm runtimeSamplerRank, trust_claim] def runtimeSampler
    (certificate : RuntimeTable.Certificate environment result block encoding := by assumption) :
    ExactBlock.Encoded.NormalizedAnswer parameters environment block encoding where
  exhibit := runtimeSamplerCode certificate
  holds := by
    refine (ExactBlock.Law.toLaw (result := result) (encoding := encoding) ⟨_, ?_⟩).holds
    let source := certificate.sourceMeaning.rename (Renaming.weaken (.real .nonneg))
      (FirstOrderContext.cons (.real .nonneg) environment)
    let delivered := runtimeSamplerMeaning certificate
    refine law_view_of
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) source
      ⟨delivered.kernel.precomp (Encoding.extend (.real .nonneg) (inner := encoding)).encode
          (Encoding.extend (.real .nonneg) (inner := encoding)).measurable,
        fun point _ defined => ?_, ⟨delivered, rfl⟩⟩
    obtain ⟨parameter, (normalizer : (Ty.real .nonneg).denote base)⟩ := point
    let input := encoding.encode parameter
    have sourceLaw : source.kernel (normalizer, input) =
        RuntimeTable.measure result.space (certificate.enumerate parameter) := by
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply source
          certificate.sourceMeaning,
        Renaming.eval_weaken, certificate.tableLaw]
    change Measure.IsNormalizable (source.kernel (normalizer, input)) at defined
    change delivered.kernel (normalizer, input) = Measure.normalize (source.kernel (normalizer, input)) defined
    have reads := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind
      (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
      ((Phrase.admitted_rename _ _).trans certificate.preparation.evidence.pure) delivered
      (RuntimeTable.samplerMeaning result (certificate.fallback.weaken (.real .nonneg)))
      (normalizer, input)
    refine reads.trans ?_
    change (RuntimeTable.samplerMeaning result (certificate.fallback.weaken (.real .nonneg))).kernel
      ((certificate.preparation.weaken (.real .nonneg)).eval (normalizer, input), normalizer, input) =
        Measure.normalize (source.kernel (normalizer, input)) defined
    rw [certificate.preparation.weaken_eval, certificate.realizes]
    have nonzero : RuntimeTable.mass (certificate.enumerate parameter) ≠ NNReal.zero := fun zero =>
      (sourceLaw ▸ defined).nonzero
        ((RuntimeTable.measure_univ result.space _).trans (congrArg ENNReal.finite zero))
    rw [RuntimeTable.sampler_kernel result (certificate.fallback.weaken (.real .nonneg)) _ _ _
      nonzero]
    rw [certificate.fallback.weaken_eval]
    exact (RuntimeTable.normalized result.space _ _ (sourceLaw ▸ defined)).trans
      (Measure.normalize_congr sourceLaw.symm _ _)

section Law

/-- The precomputed head total of a runtime table certificate as a pure scalar
in any context. -/
def runtimeMassScalarAt {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {block : Code context grade ty} (certificate : RuntimeTable.CertificateAt result block) :
    Exact.Law.Continuous.Law.Scalar context where
  value := RuntimeTable.preparedMassCode certificate.preparation
  executable := RuntimeTable.preparedMassCode_pure result.total certificate.preparationPure

/-- Law-level exact total-mass rule (`Mass block`) from a
`RuntimeTable.CertificateAt`: reads the precomputed head total of the prepared
runtime enumeration table at any parameter encoding, without requiring a
first-order context. -/
@[api rules, algorithm runtimeMassRank, trust_claim] def runtimeMassAt
    {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    (certificate : RuntimeTable.CertificateAt result block := by assumption) :
    Exact.Law.Continuous.Law.IntegralAnswer encode block fun _ => ENNReal.one :=
  Exact.Law.Continuous.Law.integralAnswer block certificate.sourceSafe
    (fun parameter => by
      have total := Exact.Normalized.Kernel.lawMeasure_univ result
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning block certificate.sourceSafe (encode parameter)))
      rw [lintegral_const, ENNReal.one_mul, ← total,
        Meaning.FirstOrder.Values.lawMeasure_embed, certificate.tableLaw,
        RuntimeTable.measure_univ]
      change ENNReal.finite (RuntimeTable.mass (certificate.enumerate (encode parameter))) =
        ENNReal.finite (Meaning.Safe.Meaning.meaning
          (RuntimeTable.preparedMassCode certificate.preparation)
          (Meaning.Safe.of_pure (RuntimeTable.preparedMassCode_pure result.total
            certificate.preparationPure) _) (encode parameter))
      rw [RuntimeTable.preparedMassCode_meaning result certificate.preparationPure,
        certificate.realizes, Surface.Derived.ListLaw.denoteDecode_encode,
        RuntimeTable.preparedMass_prepare])
    ⟨runtimeMassScalarAt certificate, fun _ => rfl⟩

/-- Bind preparation once and draw from the prepared runtime table in any
context. -/
def runtimeSamplerCodeAt {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {block : Code context grade ty} (certificate : RuntimeTable.CertificateAt result block) :
    Code ((.real .nonneg) :: context) .prob ty :=
  ch% normalizer ⊢ do
    let prepared := certificate.preparation
    RuntimeTable.samplerCode (certificate.fallback.weaken (.real .nonneg))

/-- The law-level runtime sampler is safe at every environment. -/
theorem runtimeSamplerCodeAt_safe {context : Ctx} {ty : Ty} {result : FirstOrder ty}
    {grade : Grade} {block : Code context grade ty}
    (certificate : RuntimeTable.CertificateAt result block) :
    Meaning.Safe (runtimeSamplerCodeAt certificate) Set.univ :=
  Meaning.Safe.Meaning.bind_safe _ _
    (Meaning.Safe.ret
      (Meaning.Safe.of_pure ((Phrase.admitted_rename _ _).trans certificate.preparationPure) _))
    (Meaning.Safe.safe_restrict _ (fun _ _ => trivial)
      (RuntimeTable.samplerCode_safe result.total
        ((Phrase.admitted_rename _ _).trans certificate.fallbackPure)))

/-- Law-level exact conditional normalized-sampler rule (`NormalizedSampler
block`) from a `RuntimeTable.CertificateAt` at any parameter encoding, without
requiring a first-order context. -/
@[api rules, algorithm runtimeSamplerRank, trust_claim] def runtimeSamplerAt
    {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    (certificate : RuntimeTable.CertificateAt result block := by assumption) :
    Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg)) where
  exhibit := runtimeSamplerCodeAt certificate
  holds := by
    have sourceSafe := Meaning.Safe.rename block (Renaming.weaken (.real .nonneg))
      certificate.sourceSafe
    have samplerSafe := runtimeSamplerCodeAt_safe certificate
    refine ⟨_, _, Core.Law.lawDenotation _ sourceSafe, fun point guard => ?_, ⟨samplerSafe, rfl⟩⟩
    obtain ⟨normalizer, parameter⟩ := point
    obtain ⟨_, ready⟩ := guard
    show Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
        (Meaning.Safe.Meaning.meaning (runtimeSamplerCodeAt certificate) samplerSafe
          (normalizer, encode parameter)) =
      Probability.QuasiBorel.SFinite.rescale (Meaning.Space.Types.space ty)
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning (block.weaken (.real .nonneg)) sourceSafe
            (normalizer, encode parameter)))
    apply Meaning.FirstOrder.Values.lawMeasure_injective .sfin result
    have viewed : (Meaning.FirstOrder.Values.lawMeasure .sfin result
        (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning (block.weaken (.real .nonneg)) sourceSafe
            (normalizer, encode parameter)))).IsNormalizable :=
      (Exact.Normalized.Kernel.normalizable_iff result _).mpr ready
    rw [Exact.Normalized.Kernel.lawMeasure_rescale result _ viewed]
    have sourceEq :
        Meaning.FirstOrder.Values.lawMeasure .sfin result
            (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
              (Meaning.Safe.Meaning.meaning (block.weaken (.real .nonneg)) sourceSafe
                (normalizer, encode parameter))) =
          RuntimeTable.measure result.space (certificate.enumerate (encode parameter)) := by
      rw [Meaning.FirstOrder.Values.lawMeasure_embed,
        Meaning.Safe.Meaning.weaken block certificate.sourceSafe sourceSafe normalizer
          (encode parameter)]
      exact certificate.tableLaw (encode parameter)
    have nonzero : RuntimeTable.mass (certificate.enumerate (encode parameter)) ≠ NNReal.zero :=
      fun zero =>
        (sourceEq ▸ viewed).nonzero
          ((RuntimeTable.measure_univ result.space _).trans (congrArg ENNReal.finite zero))
    have prepWeakPure : Core.Pure (certificate.preparation.weaken (.real .nonneg)) :=
      (Phrase.admitted_rename _ _).trans certificate.preparationPure
    have fallbackWeakPure : Core.Pure (certificate.fallback.weaken (.real .nonneg)) :=
      (Phrase.admitted_rename _ _).trans certificate.fallbackPure
    have prepRetSafe : Meaning.Safe (.ret (certificate.preparation.weaken (.real .nonneg)))
        Set.univ :=
      Meaning.Safe.ret (Meaning.Safe.of_pure prepWeakPure _)
    have bodySafe := RuntimeTable.samplerCode_safe result.total fallbackWeakPure
    have bindEq :
        Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
            (Meaning.Safe.Meaning.meaning (runtimeSamplerCodeAt certificate) samplerSafe
              (normalizer, encode parameter)) =
          Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)
            (Meaning.Safe.Meaning.meaning
              (RuntimeTable.samplerCode (certificate.fallback.weaken (.real .nonneg))) bodySafe
              (Meaning.Safe.Meaning.meaning (certificate.preparation.weaken (.real .nonneg))
                (Meaning.Safe.of_pure prepWeakPure _) (normalizer, encode parameter),
                normalizer, encode parameter)) := by
      have bindSafe : Meaning.Safe
          (.bind (.ret (certificate.preparation.weaken (.real .nonneg)))
            (RuntimeTable.samplerCode (certificate.fallback.weaken (.real .nonneg)))) Set.univ :=
        Meaning.Safe.Meaning.bind_safe _ _ prepRetSafe
          (Meaning.Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)
      change Meaning.Space.Monad.Laws.embed (Grade.prob.join Grade.prob) (Meaning.Space.Types.space ty)
          (Meaning.Safe.Meaning.meaning
            (.bind (.ret (certificate.preparation.weaken (.real .nonneg)))
              (RuntimeTable.samplerCode (certificate.fallback.weaken (.real .nonneg))))
            bindSafe (normalizer, encode parameter)) = _
      rw [Meaning.Safe.Meaning.bind_embed_everywhere _ _ bindSafe prepRetSafe bodySafe,
        Meaning.Safe.Rules.ret_everywhere_of _ prepRetSafe (Meaning.Safe.of_pure prepWeakPure _),
        Meaning.Space.Laws.embed_unit, Probability.QuasiBorel.SFinite.pure_bind]
      rfl
    rw [bindEq, Meaning.FirstOrder.Values.lawMeasure_embed]
    have tableEq :
        Meaning.Space.Comparison.toAtomic (RuntimeTable.preparedOrder result)
            (Meaning.Safe.Meaning.meaning (certificate.preparation.weaken (.real .nonneg))
              (Meaning.Safe.of_pure prepWeakPure _) (normalizer, encode parameter)) =
          Surface.Derived.ListLaw.denoteEncode base
            (.product (.product ty (.real .nonneg)) (.real .nonneg))
            (RuntimeTable.prepare (certificate.enumerate (encode parameter))) := by
      rw [Meaning.Safe.Meaning.weaken certificate.preparation
        (Meaning.Safe.of_pure certificate.preparationPure _) (Meaning.Safe.of_pure prepWeakPure _)
        normalizer (encode parameter)]
      exact certificate.realizes (encode parameter)
    rw [RuntimeTable.samplerCode_lawMeasure result fallbackWeakPure bodySafe _ _ _ tableEq nonzero]
    exact (RuntimeTable.normalized result.space _ _ (sourceEq ▸ viewed)).trans
      (Measure.normalize_congr sourceEq.symm _ _)

end Law

end RePPL.Inference.Exact.Blocks.RuntimeBlock
