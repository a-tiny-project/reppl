module
public import RePPL.Api

public import RePPL.Inference.Exact.Blocks.RuntimeBlock
public import RePPL.Inference.Weighted.ExactBlock
meta import Trust.Claim
meta import RePPL.Inference.Core.Rules

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.RuntimeBlock

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Requests Exact.Plan Exact.Encoded Exact.Blocks.ExactBlock Probability.Measure Probability.Real Probability.Inference
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment}

def runtimeBlockRank : Core.Rules.PolicyRank := { category := .weightedDraw, value := 1500 }

def runtimeBlockCode (certificate : RuntimeTable.Certificate environment result block encoding) :
    Code context .prob (.product ty (.real .nonneg)) :=
  ExactBlock.sharedBlockCode certificate.preparation.value
    (RuntimeTable.preparedMassCode (ch% prepared ⊢ prepared))
    ((RuntimeTable.samplerCode certificate.fallback.value).weaken (.real .nonneg))

/-- Read the total from the preparation bound by the shared wrapper. -/
def runtimePreparedMass :
    ChurchValue
      (FirstOrderContext.cons (.list (.product (.product result (.real .nonneg)) (.real .nonneg)))
        environment)
      (.real .nonneg) where
  value := RuntimeTable.preparedMassCode (ch% prepared ⊢ prepared)
  evidence :=
    have tablePure : Core.Pure
        (.var .head : Val (RuntimeTable.Prepared ty :: context) (RuntimeTable.Prepared ty)) := by
      simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
        result.total]
    have pure := RuntimeTable.preparedMassCode_pure result.total tablePure
    ⟨pure, Meaning.Measurable.Evidence.valueMeasurable _ _ _ pure⟩

/-- The shared wrapper reads the prepared table's head without another fold. -/
theorem runtimePreparedMass_eval (rows : List ((ty.denote base × NNReal) × NNReal))
    (input : Env base context) :
    (runtimePreparedMass (environment := environment) (result := result)).eval
        (Surface.Derived.ListLaw.denoteEncode base
            ((ty.product (.real .nonneg)).product (.real .nonneg)) rows,
          input) = RuntimeTable.preparedMass rows := by
  exact (RuntimeTable.preparedMassCode_eval (context := RuntimeTable.Prepared ty :: context)
      (rows := .var .head) result.total
      (by
        simp [Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step, FieldList.total_step,
          result.total])
      (Surface.Derived.ListLaw.denoteEncode base
          ((ty.product (.real .nonneg)).product (.real .nonneg)) rows,
        input)).trans
    (by
      simp only [phrase_eval, Var.get]
      exact congrArg RuntimeTable.preparedMass
        (Surface.Derived.ListLaw.denoteDecode_encode base
          ((ty.product (.real .nonneg)).product (.real .nonneg)) rows))

/-- The runtime exact block has a meaning independently of the source's table
law. Its body contains one preparation binding. -/
theorem runtimeBlockMeaning
    (certificate : RuntimeTable.Certificate environment result block encoding) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.product result (.real .nonneg))
      (runtimeBlockCode certificate) :=
  ExactBlock.sharedBlockCodeFirstOrder certificate.preparation
    (runtimePreparedMass (environment := environment) (result := result))
    ((RuntimeTable.samplerMeaning result certificate.fallback).rename
      (Renaming.weaken (.real .nonneg)) _)

/-- Combined weighted-sampler rule (`WeightedSampler block`) from a
`RuntimeTable.Certificate`: builds and binds the prepared runtime table once,
sharing it between the total-mass weight readout and the proportional
categorical draw (returning weight zero at zero total mass).

Requires a `RuntimeTable.Certificate` certifying the pure preparation code,
fallback value, and exact weighted-point-mass law of `block` at every encoded
parameter, discharging proper weighting for `block`'s unnormalized `Measure` law.

Surface usage: registered for `derive` on `request s : WeightedSampler block`
with a runtime table certificate, or invoked directly via
`apply_rule runtimeBlock`. -/
@[api rules, algorithm runtimeBlockRank, trust_claim] def runtimeBlock
    (certificate : RuntimeTable.Certificate environment result block encoding := by assumption) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment block
      encoding where
  exhibit := runtimeBlockCode certificate
  holds := by
    refine (Weighted.Law.toLaw (e := environment) (o := result)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    let delivered := runtimeBlockMeaning certificate
    refine law_view_of certificate.sourceMeaning
      ⟨(delivered.kernel).precomp encoding.encode encoding.measurable, ?_, delivered, rfl⟩
    intro parameter
    change ProperlyWeighted (certificate.sourceMeaning.kernel (encoding.encode parameter))
      ((delivered.kernel) (encoding.encode parameter))
    rw [certificate.tableLaw]
    have shared := ExactBlock.sharedBlockCode_kernel certificate.preparation
      (runtimePreparedMass (environment := environment) (result := result))
      ((RuntimeTable.samplerMeaning result certificate.fallback).rename
        (Renaming.weaken (.real .nonneg)) _)
      (encoding.encode parameter)
    have weighted : (delivered.kernel) (encoding.encode parameter) =
        ((ExactBlock.blockCodeFirstOrder
            (runtimePreparedMass (environment := environment) (result := result))
            ((RuntimeTable.samplerMeaning result certificate.fallback).rename
              (Renaming.weaken (.real .nonneg)) _)).kernel)
          (certificate.preparation.eval (encoding.encode parameter),
            encoding.encode parameter) := by
      change (delivered.kernel _).map _ _ = (_ : Measure _).map _ _
      erw [shared]
    rw [weighted,
      ExactBlock.blockCode_delivers
        (runtimePreparedMass (environment := environment) (result := result))
        ((RuntimeTable.samplerMeaning result certificate.fallback).rename
          (Renaming.weaken (.real .nonneg)) _)]
    rw [certificate.realizes, runtimePreparedMass_eval, RuntimeTable.preparedMass_prepare]
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply _
        (RuntimeTable.samplerMeaning result certificate.fallback)]
    rw [Renaming.eval_weaken]
    exact RuntimeTable.properlyWeighted result.space (certificate.enumerate parameter)
      (certificate.fallback.eval (encoding.encode parameter))
      ((RuntimeTable.samplerMeaning result certificate.fallback).kernel_isProbability _)
      (RuntimeTable.sampler_kernel result certificate.fallback _ _ _)

section Law

/-- Bind runtime preparation once, shared by the head-total weight and the
proportional categorical draw, in any context. -/
def runtimeBlockCodeAt {context : Ctx} {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {block : Code context grade ty} (certificate : RuntimeTable.CertificateAt result block) :
    Code context .prob (.product ty (.real .nonneg)) :=
  ExactBlock.sharedBlockCode certificate.preparation
    (RuntimeTable.preparedMassCode (ch% prepared ⊢ prepared))
    ((RuntimeTable.samplerCode certificate.fallback).weaken (.real .nonneg))

/-- Law-level combined weighted-sampler rule (`WeightedSampler block`) from a
`RuntimeTable.CertificateAt` at any parameter encoding, sharing table
preparation without requiring a first-order context. -/
@[trust_claim] def runtimeBlockAt
    {X : Core.Law.QSpace} {context : Ctx}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
    (certificate : RuntimeTable.CertificateAt result block := by assumption) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) block where
  exhibit := runtimeBlockCodeAt certificate
  holds := by
    let headTable : Val (RuntimeTable.Prepared ty :: context) (RuntimeTable.Prepared ty) := .var .head
    have headTablePure : Core.Pure headTable := by
      simp [headTable, Core.Pure, Phrase.admitted, Ty.total_step, Fields.total_step,
        FieldList.total_step, result.total]
    let massVal : Val (RuntimeTable.Prepared ty :: context) (.real .nonneg) :=
      RuntimeTable.preparedMassCode headTable
    have massPure : Core.Pure massVal :=
      RuntimeTable.preparedMassCode_pure result.total headTablePure
    have massSafe : Meaning.Safe massVal Set.univ := Meaning.Safe.of_pure massPure Set.univ
    have prepSafe : Meaning.Safe certificate.preparation Set.univ :=
      Meaning.Safe.of_pure certificate.preparationPure Set.univ
    have samplerInnerSafe : Meaning.Safe (RuntimeTable.samplerCode certificate.fallback) Set.univ :=
      RuntimeTable.samplerCode_safe result.total certificate.fallbackPure
    have samplerWeakSafe : Meaning.Safe
        ((RuntimeTable.samplerCode certificate.fallback).weaken (.real .nonneg)) Set.univ :=
      Meaning.Safe.rename _ (Renaming.weaken (.real .nonneg)) samplerInnerSafe
    have bodySafe : Meaning.Safe
        (ExactBlock.blockCode massVal
          ((RuntimeTable.samplerCode certificate.fallback).weaken (.real .nonneg))) Set.univ :=
      ExactBlock.blockCode_safe massSafe samplerWeakSafe
    have deliveredSafe : Meaning.Safe (runtimeBlockCodeAt certificate) Set.univ :=
      Meaning.Safe.bind (Meaning.Safe.ret prepSafe) bodySafe
    refine ⟨_, _, Core.Law.lawDenotation block certificate.sourceSafe, fun parameter => ?_,
      ⟨deliveredSafe, rfl⟩⟩
    let input := encode parameter
    let prepSem := Meaning.Safe.Meaning.meaning certificate.preparation prepSafe input
    let total := Meaning.Safe.Meaning.meaning massVal massSafe (prepSem, input)
    show Probability.QuasiBorel.SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.product ty (.real .nonneg)))
          (Meaning.Safe.Meaning.meaning (runtimeBlockCodeAt certificate) deliveredSafe input))
        (Probability.QuasiBorel.SFinite.weightedLane (Meaning.Space.Types.space ty)) =
      Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
        (Meaning.Safe.Meaning.meaning block certificate.sourceSafe input)
    have hUnfold :
        Meaning.Space.Monad.Laws.embed .prob
            (Meaning.Space.Types.space (.product ty (.real .nonneg)))
            (Meaning.Safe.Meaning.meaning (runtimeBlockCodeAt certificate) deliveredSafe input) =
          Meaning.Space.Monad.Laws.embed .prob
            (Meaning.Space.Types.space (.product ty (.real .nonneg)))
            (Meaning.Safe.Meaning.meaning
              (ExactBlock.blockCode massVal
                ((RuntimeTable.samplerCode certificate.fallback).weaken (.real .nonneg)))
              bodySafe (prepSem, input)) := by
      change Meaning.Space.Monad.Laws.embed (Grade.prob.join Grade.prob)
          (Meaning.Space.Types.space (.product ty (.real .nonneg)))
          (Meaning.Safe.Meaning.meaning (.bind (.ret certificate.preparation) _)
            deliveredSafe input) = _
      erw [Meaning.Safe.Meaning.bind_embed_everywhere (.ret certificate.preparation) _
          deliveredSafe (Meaning.Safe.ret prepSafe) bodySafe input,
        Meaning.Safe.Rules.ret_everywhere_of certificate.preparation (Meaning.Safe.ret prepSafe)
          prepSafe input,
        Meaning.Space.Laws.embed_unit, Probability.QuasiBorel.SFinite.pure_bind]
      rfl
    rw [hUnfold, ExactBlock.blockCode_weightedLane massSafe samplerWeakSafe bodySafe (prepSem, input)]
    apply Meaning.FirstOrder.Values.lawMeasure_injective .sfin result
    rw [Meaning.FirstOrder.Values.lawMeasure_scale result,
      Meaning.FirstOrder.Values.lawMeasure_embed, certificate.tableLaw input]
    have hTotal : total = RuntimeTable.mass (certificate.enumerate input) := by
      change Meaning.Safe.Meaning.meaning (RuntimeTable.preparedMassCode headTable) massSafe
          (prepSem, input) = _
      rw [RuntimeTable.preparedMassCode_meaning result headTablePure]
      have hHead : Meaning.Safe.Meaning.meaning headTable
          (Meaning.Safe.of_pure headTablePure Set.univ) (prepSem, input) = prepSem := by
        rw [Meaning.Safe.Values.var_apply (context := RuntimeTable.Prepared ty :: context)
          .head _ (prepSem, input)]
        rfl
      rw [hHead, certificate.realizes input, Surface.Derived.ListLaw.denoteDecode_encode,
        RuntimeTable.preparedMass_prepare]
    change Measure.smul (ENNReal.finite total)
        (Meaning.FirstOrder.Values.lawMeasure .prob result
          (Meaning.Safe.Meaning.meaning
            ((RuntimeTable.samplerCode certificate.fallback).weaken (.real .nonneg))
            samplerWeakSafe (total, prepSem, input))) =
      RuntimeTable.measure result.space (certificate.enumerate input)
    rw [hTotal]
    by_cases hZero : RuntimeTable.mass (certificate.enumerate input) = NNReal.zero
    · rw [hZero]
      apply Measure.ext
      intro region hMeas
      rw [Measure.smul_apply_measurable _ _ hMeas]
      change ENNReal.mul ENNReal.zero _ = _
      rw [ENNReal.zero_mul]
      have hLe : (RuntimeTable.measure result.space (certificate.enumerate input) region).le
          ENNReal.zero := by
        have hMono := (RuntimeTable.measure result.space (certificate.enumerate input)).mono
          (Set.subset_univ region)
        rw [RuntimeTable.measure_univ, hZero] at hMono
        exact hMono
      exact (ENNReal.eq_zero_of_le_zero hLe).symm
    · have hNorm : Measure.IsNormalizable
          (RuntimeTable.measure result.space (certificate.enumerate input)) :=
        Measure.IsNormalizable.of_finite_mass (RuntimeTable.measure_univ result.space _) hZero
      rw [Meaning.Safe.Meaning.weaken (bound := .real .nonneg)
          (RuntimeTable.samplerCode certificate.fallback) samplerInnerSafe samplerWeakSafe
          (RuntimeTable.mass (certificate.enumerate input)) (prepSem, input),
        RuntimeTable.samplerCode_lawMeasure result certificate.fallbackPure samplerInnerSafe
          prepSem (certificate.enumerate input) input (certificate.realizes input) hZero,
        RuntimeTable.normalized result.space _ _ hNorm,
        ← RuntimeTable.measure_univ result.space (certificate.enumerate input)]
      exact Measure.smul_normalize _ hNorm

end Law

end RePPL.Inference.Exact.Blocks.RuntimeBlock
