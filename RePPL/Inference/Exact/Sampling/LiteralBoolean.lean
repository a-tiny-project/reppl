module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Sampling.RuntimeBoolean
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Sampling.LiteralBoolean

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Exact.Plan Exact.Requests Exact.Encoded Exact.Blocks.ExactBlock Exact.Blocks.BooleanDraw
open Probability.Measure Probability.Real Probability.Inference

variable {context : Ctx} {environment : FirstOrderContext context}

structure ScalarRatio (ops : Enumerate.ListOps.Carrier) {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (pure : Core.Pure code) (threshold : RatIn .unitInterval) : Prop where
  ratio : ∀ input, let pair := (Enumerate.Boolean.sourceCode ops code).eval base (Enumerate.Boolean.sourceCode_pure ops pure) input
    NNReal.div pair.2 (NNReal.add pair.1 pair.2) = Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold)

@[trust_claim] theorem literal_correct (ops : Enumerate.ListOps.Carrier) {grade : Grade}
    {source : Code context grade .bool} {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops source code) (threshold : RatIn .unitInterval)
    (scalar : ScalarRatio ops emits.pure threshold) (environment : FirstOrderContext context) :
    ∃ sourceMeaning : FirstOrderInterpretation environment .bool source,
      ∀ input (defined : Measure.IsNormalizable (sourceMeaning.kernel input)),
        (Enumerate.Threshold.thresholdMeaning environment threshold).kernel input =
          Measure.normalize (sourceMeaning.kernel input) defined := by
  obtain ⟨sourceMeaning, correct⟩ := RuntimeBoolean.sampler_correct ops emits environment
  refine ⟨sourceMeaning, fun input defined => ?_⟩
  refine Eq.trans ?_ (correct input defined)
  let pair := (Enumerate.Boolean.sourceCode ops code).eval base
    (Enumerate.Boolean.sourceCode_pure ops emits.pure) input
  have entered := FirstOrderInterpretation.kernel_ret_bind
    (.product (.real .nonneg) (.real .nonneg)) (Enumerate.Boolean.sourceCode_pure ops emits.pure)
    (RuntimeBoolean.samplerMeaning (environment := environment) ops emits.pure)
    (RuntimeBoolean.drawBodyMeaning (environment := environment)) input
  refine Eq.trans ?_ entered.symm
  change (Enumerate.Threshold.thresholdMeaning environment threshold).kernel input =
    (RuntimeBoolean.drawBodyMeaning (environment := environment)).kernel (pair, input)
  apply Measure.IsProbability.bool_ext
    ((Enumerate.Threshold.thresholdMeaning environment threshold).kernel_isProbability input)
    ((RuntimeBoolean.drawBodyMeaning (environment := environment)).kernel_isProbability
      (pair, input))
  have trueEval : (RuntimeBoolean.trueWeight (environment := environment)).eval
        (Renaming.eval base Renaming.id (pair, input)) = pair.2 := by
    simp only [Renaming.eval_id, RuntimeBoolean.trueWeight, RuntimeBoolean.trueWeightCode,
      ChurchValue.eval, phrase_eval, Var.get]
  have totalEval : (RuntimeBoolean.totalWeight (environment := environment)).eval (pair, input) =
      NNReal.add pair.1 pair.2 := by
    simp only [RuntimeBoolean.totalWeight, RuntimeBoolean.totalWeightCode, ChurchValue.eval,
      phrase_eval, Var.get, BinaryOp.eval]
    rfl
  have bounded : NNReal.le
      (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold))
      NNReal.one := by
    change Probability.Real.Construction.Dedekind.le
      (Probability.Real.Construction.Dedekind.selection.ofRat threshold.val)
      Probability.Real.Construction.Dedekind.one
    rw [← Probability.Real.Construction.Dedekind.ofRat_one]
    exact (Probability.Real.Construction.Dedekind.ofRat_le_iff _ _).mpr
      (Domain.holdsRat_unitInterval threshold.property).2
  have observed :=
    drawInterpretation_true (RuntimeBoolean.trueWeight (environment := environment)) Renaming.id
      (RuntimeBoolean.totalWeight (environment := environment)) (pair, input) (by
        rw [trueEval, totalEval, scalar.ratio input]
        exact bounded)
  rw [trueEval, totalEval, scalar.ratio input] at observed
  refine Eq.trans ?_ observed.symm
  rw [Enumerate.Threshold.threshold_kernel, Enumerate.Boolean.measure_true]
  simp only [Enumerate.Boolean.masses, NNReal.add_zero]

@[trust_claim] theorem literal_normalizable (ops : Enumerate.ListOps.Carrier) {grade : Grade}
    {source : Code context grade .bool} {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops source code) (threshold : RatIn .unitInterval)
    (scalar : ScalarRatio ops emits.pure threshold) (positive : 0 < threshold.val)
    (environment : FirstOrderContext context)
    (meaning : FirstOrderInterpretation environment .bool source) (input : Env base context) :
    Measure.IsNormalizable (meaning.kernel input) := by
  obtain ⟨reading, exactMasses⟩ := Enumerate.Boolean.sourceCode_correct ops emits environment
  let pair := (Enumerate.Boolean.sourceCode ops code).eval base
    (Enumerate.Boolean.sourceCode_pure ops emits.pure) input
  have same := FirstOrderInterpretation.kernel_congr reading meaning rfl
  have total : meaning.kernel input Set.univ = ENNReal.finite (NNReal.add pair.1 pair.2) := by
    have split := lintegral_bool (reading.kernel input) (fun _ => ENNReal.one)
    rw [lintegral_const, ENNReal.one_mul, ENNReal.mul_one, ENNReal.mul_one, ← (exactMasses input).1,
      ← (exactMasses input).2, same] at split
    exact split
  apply Measure.IsNormalizable.of_finite_mass total
  intro zero
  have ratio := scalar.ratio input
  change NNReal.div pair.2 (NNReal.add pair.1 pair.2) = _ at ratio
  rw [zero] at ratio
  have vanished : NNReal.div pair.2 NNReal.zero = NNReal.zero := by
    apply NNReal.ext
    rw [NNReal.toReal_div, NNReal.toReal_zero, Probability.Real.Construction.Dedekind.div_zero]
  have nonzero : Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold) ≠
      NNReal.zero := (NNReal.zero_lt_iff_ne_zero _).mp (by
    change Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.zero
      (Probability.Real.Construction.Dedekind.selection.ofRat threshold.val)
    rw [← Probability.Real.Construction.Dedekind.ofRat_zero]
    exact (Probability.Real.Construction.Dedekind.ofRat_lt_iff _ _).mpr positive)
  exact nonzero (ratio.symm.trans vanished)

def scoredThreshold (threshold : RatIn .unitInterval)
    (likelihood : Val (.bool :: context) (.real .nonneg)) : Code context .sfin .bool :=
  ch% do
    let outcome ← Code.flip threshold
    score likelihood
    return outcome

def scoredCode (threshold : RatIn .unitInterval)
    (likelihood : Val (.bool :: context) (.real .nonneg)) :
    Val context (Enumerate.Walk.Accum Enumerate.ListOps.listCarrier .bool) :=
  let outcome : Val (.unit :: .bool :: context) .bool := ch% outcome, scored ⊢ outcome
  Enumerate.Walk.bindCode Enumerate.ListOps.listCarrier
    (Enumerate.Walk.scoreBindCode Enumerate.ListOps.listCarrier
      (Enumerate.Walk.retCode Enumerate.ListOps.listCarrier outcome) likelihood)
    (Enumerate.Threshold.thresholdCode Enumerate.ListOps.listCarrier threshold)

@[trust_claim] theorem emits_scored (threshold : RatIn .unitInterval)
    {likelihood : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure likelihood) :
    Enumerate.Walk.Emits Enumerate.ListOps.listCarrier (scoredThreshold threshold likelihood)
      (scoredCode threshold likelihood) :=
  Enumerate.Walk.emits_bind Enumerate.ListOps.listCarrier .bool rfl
    (Enumerate.Threshold.emits_threshold Enumerate.ListOps.listCarrier threshold)
    (Enumerate.Walk.emits_scoreBind Enumerate.ListOps.listCarrier rfl pure
      (Enumerate.Walk.emits_ret Enumerate.ListOps.listCarrier rfl rfl))

@[trust_claim] theorem scored_masses (threshold : RatIn .unitInterval)
    {likelihood : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure likelihood)
    (input : Env base context) :
    (Enumerate.Boolean.sourceCode Enumerate.ListOps.listCarrier
          (scoredCode threshold likelihood)).eval
        base
        (Enumerate.Boolean.sourceCode_pure Enumerate.ListOps.listCarrier
          (emits_scored threshold pure).pure)
        input =
      (NNReal.mul
          (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdComplement threshold))
          (likelihood.eval base pure (false, input)),
        NNReal.mul (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold))
          (likelihood.eval base pure (true, input))) := by
  have retEmits := Enumerate.Walk.emits_ret Enumerate.ListOps.listCarrier
    (value := (.var (.tail .head) : Val (.unit :: .bool :: context) .bool)) rfl rfl
  have nextPure :=
    (Enumerate.Walk.emits_scoreBind Enumerate.ListOps.listCarrier rfl pure retEmits).pure
  refine (Enumerate.Boolean.readCode_eval Enumerate.ListOps.listCarrier
      (Enumerate.Walk.startCode_pure Enumerate.ListOps.listCarrier rfl
        (emits_scored threshold pure).pure)
      input).trans
    ?_
  rw [Enumerate.Walk.eval_startCode Enumerate.ListOps.listCarrier rfl
      (emits_scored threshold pure).pure input]
  simp only [scoredCode]
  rw [Enumerate.Walk.eval_bindCode Enumerate.ListOps.listCarrier rfl rfl nextPure
      (Enumerate.Threshold.thresholdCode_pure Enumerate.ListOps.listCarrier threshold) input,
    Enumerate.Walk.eval_startCode Enumerate.ListOps.listCarrier rfl
      (Enumerate.Threshold.thresholdCode_pure Enumerate.ListOps.listCarrier threshold) input]
  have rest : Core.Pure (.var .head : Val
    (Enumerate.ListOps.listCarrier.Rows .bool :: .real .nonneg :: context)
    (Enumerate.ListOps.listCarrier.Rows .bool)) := Enumerate.ListOps.listCarrier.total rfl
  have inner := Enumerate.ListOps.listCarrier.cons_pure
    (row := Enumerate.Threshold.thresholdRow Enumerate.ListOps.listCarrier true
      (Carrier.Threshold.thresholdValue threshold))
    rfl rfl rest
  have table : ∀ weight rows,
      Enumerate.ListOps.listCarrier.read
          ((Enumerate.Threshold.thresholdCode Enumerate.ListOps.listCarrier threshold).eval base
            (Enumerate.Threshold.thresholdCode_pure Enumerate.ListOps.listCarrier threshold) input
            weight rows) =
        (false,
            NNReal.mul weight
              (Enumerate.Threshold.thresholdMass
                (Carrier.Threshold.thresholdComplement threshold))) ::
          (true,
            NNReal.mul weight
              (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold))) ::
          Enumerate.ListOps.listCarrier.read rows := by
    intro weight rows
    simp only [Enumerate.Threshold.thresholdCode, phrase_eval, Ty.share]
    rw [Enumerate.ListOps.listCarrier.read_cons rfl
        (show Core.Pure (Enumerate.Threshold.thresholdRow Enumerate.ListOps.listCarrier false
          (Carrier.Threshold.thresholdComplement threshold))
          from rfl)
        inner,
      Enumerate.ListOps.listCarrier.read_cons rfl
        (show Core.Pure (Enumerate.Threshold.thresholdRow Enumerate.ListOps.listCarrier true
          (Carrier.Threshold.thresholdValue threshold))
          from rfl)
        rest]
    simp only [Enumerate.Threshold.thresholdRow, phrase_eval, Var.get, BinaryOp.eval]
    rfl
  have scored : ∀ (value : Bool) weight rows,
      Enumerate.ListOps.listCarrier.read
          ((Enumerate.Walk.scoreBindCode Enumerate.ListOps.listCarrier
              (Enumerate.Walk.retCode Enumerate.ListOps.listCarrier (.var (.tail .head)))
              likelihood).eval
            base nextPure (value, input) weight rows) =
        (value, NNReal.mul weight (likelihood.eval base pure (value, input))) ::
          Enumerate.ListOps.listCarrier.read rows := by
    intro value weight rows
    simp only [Enumerate.Walk.scoreBindCode, Enumerate.Walk.retCode, phrase_eval, Var.get,
      BinaryOp.eval, Ty.share]
    rw [Enumerate.ListOps.listCarrier.read_cons]
    case total => rfl
    case rowPure => rfl
    case restPure => exact Enumerate.ListOps.listCarrier.total rfl
    simp only [phrase_eval, Var.get]
    rfl
  have one : LiteralForm.denote base (place := .top) (.real .nonneg) (⟨1, rfl⟩ : RatIn .nonneg) =
      NNReal.one := NNReal.ofRat_one
  rw [table, Enumerate.ListOps.listCarrier.read_empty, List.foldr_cons, List.foldr_cons,
    List.foldr_nil, scored, scored, Enumerate.ListOps.listCarrier.read_empty]
  simp only [Enumerate.Boolean.masses, one, NNReal.one_mul, NNReal.add_zero]

@[trust_claim] theorem literal_ratio (onFalse onTrue : Probability.Discrete.NNRat)
    (threshold : RatIn .unitInterval)
    (ratio : onTrue.val / (onFalse.val + onTrue.val) = threshold.val) :
    NNReal.div (Enumerate.Threshold.thresholdMass onTrue)
        (NNReal.add (Enumerate.Threshold.thresholdMass onFalse)
          (Enumerate.Threshold.thresholdMass onTrue)) =
      Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold) := by
  apply NNReal.ext
  change NNReal.toReal (NNReal.div (NNReal.ofRat onTrue.val onTrue.nonnegative)
    (NNReal.add (NNReal.ofRat onFalse.val onFalse.nonnegative)
      (NNReal.ofRat onTrue.val onTrue.nonnegative))) =
        NNReal.toReal (NNReal.ofRat (Carrier.Threshold.thresholdValue threshold).val
          (Carrier.Threshold.thresholdValue threshold).nonnegative)
  rw [NNReal.toReal_div, NNReal.toReal_add, NNReal.toReal_ofRat, NNReal.toReal_ofRat,
    NNReal.toReal_ofRat, ← Probability.Real.Construction.Dedekind.ofRat_add,
    ← Probability.Real.Construction.Dedekind.ofRat_div, ratio]
  rfl

@[trust_claim] theorem scored_scalar {context : Ctx} (threshold posterior : RatIn .unitInterval)
    (onFalse onTrue : RatIn .nonneg)
    (ratio : ((Carrier.Threshold.thresholdValue threshold * onTrue.toNNRat).val) /
        (((Carrier.Threshold.thresholdComplement threshold * onFalse.toNNRat).val) +
          ((Carrier.Threshold.thresholdValue threshold * onTrue.toNNRat).val)) = posterior.val) :
    ScalarRatio Enumerate.ListOps.listCarrier
      (emits_scored (context := context) threshold
        (likelihood := ch% outcome ⊢ if outcome then onTrue else onFalse) rfl).pure
      posterior := by
  refine ⟨fun input => ?_⟩
  rw [scored_masses threshold rfl input]
  have multiplied (left right : Probability.Discrete.NNRat) : NNReal.mul
        (Enumerate.Threshold.thresholdMass left) (Enumerate.Threshold.thresholdMass right) =
      Enumerate.Threshold.thresholdMass (left * right) :=
    (NNReal.ofRat_mul left.val right.val left.nonnegative right.nonnegative).symm
  simp only [phrase_eval, Var.get]
  rw [show LiteralForm.denote base (place := .top) (.real .nonneg) onTrue =
      Enumerate.Threshold.thresholdMass onTrue.toNNRat
      from rfl,
    show LiteralForm.denote base (place := .top) (.real .nonneg) onFalse =
      Enumerate.Threshold.thresholdMass onFalse.toNNRat
      from rfl,
    multiplied, multiplied]
  exact literal_ratio _ _ posterior ratio

@[reducible] def normalizerEncoding {α : Type} {parameters : Space α}
    (encoding : Encoding parameters environment) :
    Encoding (Space.product parameters (FirstOrder.real .nonneg).space) environment :=
  ⟨fun point => encoding.encode point.1,
    MeasurableMap.comp encoding.measurable (Space.first_measurable _ _)⟩

abbrev LiteralAnswer {α : Type} (parameters : Space α) (environment : FirstOrderContext context)
    (grade : Grade) (source : Code context grade .bool)
    (encoding : Encoding parameters environment) :=
  Core.Law.LawAnswer
    ((normalizedRequest (Encoded.churchFamily
        (Space.product parameters (FirstOrder.real .nonneg).space) environment .bool .prob
        (normalizerEncoding encoding))).pullback
      (familyView (Space.product parameters (FirstOrder.real .nonneg).space) environment .bool
        (normalizerEncoding encoding).encode (normalizerEncoding encoding).measurable))
    source

@[macro_inline, trust_claim] def literalSampler {α : Type} {parameters : Space α} {grade : Grade}
    {source : Code context grade .bool} {encoding : Encoding parameters environment}
    (ops : Enumerate.ListOps.Carrier) {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops source code) (threshold : RatIn .unitInterval)
    (scalar : ScalarRatio ops emits.pure threshold) :
    LiteralAnswer parameters environment grade source encoding where
  exhibit := Code.flip threshold
  holds := by
    obtain ⟨sourceMeaning, correct⟩ := literal_correct ops emits threshold scalar environment
    let delivered := Enumerate.Threshold.thresholdMeaning environment threshold
    refine law_view_of (measurable := (normalizerEncoding encoding).measurable) sourceMeaning
      ⟨delivered.kernel.precomp (normalizerEncoding encoding).encode
          (normalizerEncoding encoding).measurable,
        fun point _ defined => correct (encoding.encode point.1) defined, delivered, rfl⟩

end RePPL.Inference.Exact.Sampling.LiteralBoolean
