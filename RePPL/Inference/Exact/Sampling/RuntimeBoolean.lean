module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Boolean
public import RePPL.Inference.Exact.Enumerate.Threshold
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Exact.Blocks.BooleanDraw
import RePPL.Inference.Exact.Inner.ThresholdCondition
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Sampling.RuntimeBoolean

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Countable Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Exact.Plan Exact.Encoded Exact.Blocks.ExactBlock Exact.Blocks.TableBlock Exact.Blocks.BooleanDraw
open Probability.Measure Probability.Real Probability.Inference

variable {context : Ctx} {environment : FirstOrderContext context}

abbrev Masses : Ty := .product (.real .nonneg) (.real .nonneg)

ch def trueWeightCode over context (masses : Masses) ⊢ ℝ≥0 := masses.2

ch def totalWeightCode over context (masses : Masses) ⊢ ℝ≥0 := masses.1 + masses.2

def trueWeight :
    ChurchValue (FirstOrderContext.cons (.product (.real .nonneg) (.real .nonneg)) environment)
      (.real .nonneg) :=
  ⟨trueWeightCode, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ _ _ rfl⟩⟩

def totalWeight :
    ChurchValue (FirstOrderContext.cons (.product (.real .nonneg) (.real .nonneg)) environment)
      (.real .nonneg) :=
  ⟨totalWeightCode, ⟨rfl, Meaning.Measurable.Evidence.valueMeasurable _ _ _ rfl⟩⟩

ch def drawBody over context (masses : Masses) ⊢ Prob 𝔹 :=
  drawCode (trueWeightCode (context := context)) Renaming.id (totalWeightCode (context := context))

theorem drawBodyMeaning :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product (.real .nonneg) (.real .nonneg)) environment) .bool
      (drawBody (context := context)) :=
  drawInterpretation (trueWeight (environment := environment)) Renaming.id
    (totalWeight (environment := environment))

def samplerCode (ops : Enumerate.ListOps.Carrier)
    (code : Val context (Enumerate.Walk.Accum ops .bool)) : Code context .prob .bool :=
  ch% do
    let masses := Enumerate.Boolean.sourceCode ops code
    drawBody

theorem sampler_runnable (ops : Enumerate.ListOps.Carrier)
    {code : Val context (Enumerate.Walk.Accum ops .bool)} (pure : Core.Pure code) :
    Runnable (samplerCode ops code) :=
  Runnable.bind _ _ (Runnable.ret _ (Enumerate.Boolean.sourceCode_pure ops pure))
    (Runnable.bind _ _ (Runnable.uniform _)
      (Runnable.ret _ (Bool.and_eq_true_iff.mpr ⟨rfl, Code.weightQuotient_pure rfl rfl⟩)))

theorem samplerMeaning (ops : Enumerate.ListOps.Carrier)
    {code : Val context (Enumerate.Walk.Accum ops .bool)} (pure : Core.Pure code) :
    FirstOrderInterpretation environment .bool (samplerCode ops code) :=
  (FirstOrderInterpretation.ret (o := .product (.real .nonneg) (.real .nonneg))
      (Enumerate.Boolean.sourceCode_pure ops pure)).bind
    (drawBodyMeaning (environment := environment))

noncomputable def measure (pair : Masses.denote base) : Measure FirstOrder.bool.space :=
  RuntimeTable.measure FirstOrder.bool.space [(false, pair.1), (true, pair.2)]

theorem pairMeasure_false (pair : Masses.denote base) :
    measure pair (Set.singleton false) = ENNReal.finite pair.1 := by
  rw [measure, Enumerate.Boolean.measure_false]
  simp only [Enumerate.Boolean.masses, NNReal.add_zero]

theorem pairMeasure_true (pair : Masses.denote base) :
    measure pair (Set.singleton true) = ENNReal.finite pair.2 := by
  rw [measure, Enumerate.Boolean.measure_true]
  simp only [Enumerate.Boolean.masses, NNReal.add_zero]

theorem measure_univ (pair : Masses.denote base) :
    measure pair Set.univ = ENNReal.finite (NNReal.add pair.1 pair.2) := by
  have split := lintegral_bool (measure pair) (fun _ => ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, ENNReal.mul_one, ENNReal.mul_one, pairMeasure_false,
    pairMeasure_true] at split
  exact split

def expectCode (test : Val (.bool :: context) (.real .nonneg)) :
    Val (Masses :: context) (.real .nonneg) :=
  let testAtTable := test.rename (Renaming.lift (Renaming.weaken Masses))
  ch% masses ⊢
    masses.1 * (fun (outcome : 𝔹) => testAtTable) false +
    masses.2 * (fun (outcome : 𝔹) => testAtTable) true

theorem expectCode_pure {test : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure test) :
    Core.Pure (expectCode test) := by
  have renamed := (Phrase.admitted_rename test (Renaming.lift (Renaming.weaken Masses))).trans pure
  simp [expectCode, Core.Pure, Phrase.admitted, total_reads, renamed]

theorem expectCode_eval {test : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure test)
    (pair : Masses.denote base) (input : Env base context) :
    ENNReal.finite ((expectCode test).eval base (expectCode_pure pure) (pair, input)) =
      lintegral (measure pair) fun value =>
        ENNReal.finite (test.eval base pure (value, input)) := by
  rw [lintegral_bool, pairMeasure_false, pairMeasure_true]
  simp only [expectCode, phrase_eval, Var.get, BinaryOp.eval, Phrase.eval_rename, JDen.comap,
    Ty.share, LiteralForm.denote, Renaming.eval_lift, Renaming.eval_weaken]
  rfl

theorem drawBody_kernel (environment : FirstOrderContext context) (pair : Masses.denote base)
    (input : Env base context) :
    Measure.smul (measure pair Set.univ)
        ((drawBodyMeaning (environment := environment)).kernel (pair, input)) = measure pair := by
  let mass := NNReal.add pair.1 pair.2
  have total : measure pair Set.univ = ENNReal.finite mass := measure_univ pair
  by_cases zero : mass = NNReal.zero
  · have empty : measure pair = Measure.zero _ :=
      (Measure.eq_zero_iff_univ_eq_zero _).mpr (total.trans (congrArg ENNReal.finite zero))
    rw [total, zero]
    change Measure.smul ENNReal.zero _ = _
    rw [Measure.zero_smul, empty]
  · have defined : Measure.IsNormalizable (measure pair) :=
      Measure.IsNormalizable.of_finite_mass total zero
    have below : NNReal.le pair.2 mass := by
      change ENNReal.le (ENNReal.finite pair.2) (ENNReal.finite mass)
      rw [← pairMeasure_true, ← total]
      exact (measure pair).mono (Set.subset_univ (Set.singleton true))
    have atMostOne : NNReal.le (NNReal.div pair.2 mass) NNReal.one := by
      apply NNReal.le_of_mul_le_mul_right ((NNReal.zero_lt_iff_ne_zero _).mpr zero)
      rw [NNReal.div_mul_cancel _ zero, NNReal.one_mul]
      exact below
    have trueEval : (trueWeight (environment := environment)).eval
          (Renaming.eval base Renaming.id (pair, input)) = pair.2 := by
      simp only [Renaming.eval_id, trueWeight, trueWeightCode, ChurchValue.eval, phrase_eval,
        Var.get]
    have totalEval : (totalWeight (environment := environment)).eval (pair, input) = mass := by
      simp only [totalWeight, totalWeightCode, ChurchValue.eval, phrase_eval, Var.get,
        BinaryOp.eval]
      rfl
    have normalized : Measure.normalize (measure pair) defined =
        (drawBodyMeaning (environment := environment)).kernel (pair, input) := by
      apply Measure.IsProbability.bool_ext (Measure.normalize_isProbability _ _)
        ((drawBodyMeaning (environment := environment)).kernel_isProbability (pair, input))
      rw [Measure.normalize_eq_of_total_eq (measure pair) defined total,
        Measure.smul_apply_measurable _ _ (Space.discrete_measurable _), pairMeasure_true,
        ENNReal.finite_mul_finite, Exact.Inner.ThresholdCondition.reciprocal_mul]
      have observed :=
        drawInterpretation_true (trueWeight (environment := environment)) Renaming.id
          (totalWeight (environment := environment)) (pair, input) (by
            rw [trueEval, totalEval]
            exact atMostOne)
      rw [trueEval, totalEval] at observed
      exact observed.symm
    rw [← normalized]
    exact Measure.smul_normalize (measure pair) defined

noncomputable def form : Enumerate.Form.TableForm .bool where
  Table := Masses
  table := .product (.real .nonneg) (.real .nonneg)
  measure := measure
  expect := expectCode
  expect_pure := expectCode_pure
  expect_eval := fun {_} _ {_} pure pair input => expectCode_eval pure pair input
  draw := drawBody
  drawMeaning := fun environment => drawBodyMeaning (environment := environment)
  draw_kernel := drawBody_kernel

@[trust_claim] noncomputable def certificate (ops : Enumerate.ListOps.Carrier) {grade : Grade}
    {source : Code context grade .bool} {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops source code) {α : Type} {parameters : Space α}
    {encoding : Encoding parameters environment} :
    TableCertificate environment .bool source encoding form.toIntegralForm := by
  refine { table :=
             ⟨Enumerate.Boolean.sourceCode ops code,
               Enumerate.Boolean.sourceCode_pure ops emits.pure,
               Meaning.Measurable.Evidence.valueMeasurable _ _ _
                 (Enumerate.Boolean.sourceCode_pure ops emits.pure)⟩
           sourceMeaning := ⟨(emits.sound environment .bool).elim fun meaning _ => meaning.safe⟩
           tableLaw := ?_ }
  intro parameter
  obtain ⟨meaning, law⟩ := Enumerate.Boolean.sourceCode_correct ops emits environment
  apply Measure.ext_of_atoms Enumeration.bool.encode Enumeration.bool.encode_injective
    (fun _ => Space.discrete_measurable _)
  intro point
  cases point
  · exact (law (encoding.encode parameter)).1.symm.trans (pairMeasure_false _).symm
  · exact (law (encoding.encode parameter)).2.symm.trans (pairMeasure_true _).symm

@[trust_claim] theorem sampler_correct (ops : Enumerate.ListOps.Carrier) {grade : Grade}
    {source : Code context grade .bool} {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops source code) (environment : FirstOrderContext context) :
    ∃ sourceMeaning : FirstOrderInterpretation environment .bool source,
      ∀ input (defined : Measure.IsNormalizable (sourceMeaning.kernel input)),
        (samplerMeaning (environment := environment) ops emits.pure).kernel input =
          Measure.normalize (sourceMeaning.kernel input) defined := by
  let certified :=
    certificate (environment := environment) (encoding := Encoding.closed environment) ops emits
  refine ⟨certified.sourceMeaning, fun input defined => ?_⟩
  have entered := FirstOrderInterpretation.kernel_ret_bind
    (.product (.real .nonneg) (.real .nonneg)) (Enumerate.Boolean.sourceCode_pure ops emits.pure)
    (samplerMeaning (environment := environment) ops emits.pure)
    (drawBodyMeaning (environment := environment)) input
  refine entered.trans ?_
  change (drawBodyMeaning (environment := environment)).kernel (certified.table.eval input, input) = _
  have same := certified.tableLaw input
  change certified.sourceMeaning.kernel input = measure (certified.table.eval input) at same
  have tableDefined : Measure.IsNormalizable (measure (certified.table.eval input)) :=
    same ▸ defined
  exact (Measure.normalize_eq_of_smul_eq _ tableDefined _
      (drawBody_kernel environment (certified.table.eval input) input)).symm.trans
    (Measure.normalize_congr same.symm _ _)

variable {α : Type} {parameters : Space α} {grade : Grade} {source : Code context grade .bool}
  {encoding : Encoding parameters environment}

@[trust_claim] def sampler (ops : Enumerate.ListOps.Carrier)
    {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops source code) :
    Encoded.NormalizedAnswer parameters environment source encoding where
  exhibit := (samplerCode ops code).weaken (.real .nonneg)
  holds := by
    refine (Law.toLaw (result := FirstOrder.bool) (encoding := encoding) ⟨_, ?_⟩).holds
    obtain ⟨sourceMeaning, correct⟩ := sampler_correct ops emits environment
    let outer := FirstOrderContext.cons (.real .nonneg) environment
    let source := sourceMeaning.rename (Renaming.weaken (.real .nonneg)) outer
    let delivered := (samplerMeaning (environment := environment) ops emits.pure).rename
      (Renaming.weaken (.real .nonneg)) outer
    refine law_view_of
      (measurable := (Encoding.extend (.real .nonneg) (inner := encoding)).measurable) source
      ⟨delivered.kernel.precomp (Encoding.extend (.real .nonneg) (inner := encoding)).encode
          (Encoding.extend (.real .nonneg) (inner := encoding)).measurable,
        fun point _ defined => ?_, ⟨delivered, rfl⟩⟩
    obtain ⟨parameter, normalizer⟩ := point
    change delivered.kernel (normalizer, encoding.encode parameter) =
      Measure.normalize (source.kernel (normalizer, encoding.encode parameter)) defined
    rw [FirstOrderInterpretation.kernel_rename_apply delivered
        (samplerMeaning (environment := environment) ops emits.pure),
      Renaming.eval_weaken]
    have same := FirstOrderInterpretation.kernel_rename_apply source sourceMeaning
      (normalizer, encoding.encode parameter)
    rw [Renaming.eval_weaken] at same
    exact (correct (encoding.encode parameter) (same ▸ defined)).trans
      (Measure.normalize_congr same.symm _ _)

end RePPL.Inference.Exact.Sampling.RuntimeBoolean
