module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Walk.Basic
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Meaning.Retry.Threshold
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Measure.Integral.Lebesgue.Extensionality
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Threshold

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Uniform Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Probability.Measure Probability.Measure.Real Probability.Real Probability.Discrete

variable (ops : ListOps.Carrier) {context : Ctx}

def thresholdWeight (weight : NNRat) : RatIn .nonneg :=
  ⟨weight.val, decide_eq_true weight.nonnegative⟩

noncomputable abbrev thresholdMass (weight : NNRat) : NNReal :=
  LiteralForm.denote base (place := .top) (.real .nonneg) (thresholdWeight weight)

def thresholdRow (value : Bool) (weight : NNRat) :
    Val (ops.Rows .bool :: .real .nonneg :: context) (.product .bool (.real .nonneg)) :=
  ch% accumulated, rows ⊢ (value, accumulated * thresholdWeight weight)

def thresholdCode (threshold : RatIn .unitInterval) : Val context (Walk.Accum ops .bool) :=
  let body := ops.cons (thresholdRow ops false (Carrier.Threshold.thresholdComplement threshold))
    (ops.cons (thresholdRow ops true (Carrier.Threshold.thresholdValue threshold))
      (ch% accumulated, rows ⊢ rows))
  ch% fun (accumulated : ℝ≥0) => fun (rows : ops.Rows .bool) => body

theorem thresholdCode_pure (threshold : RatIn .unitInterval) :
    Core.Pure (thresholdCode ops (context := context) threshold) := by
  have rest : Core.Pure
      (.var .head : Val (ops.Rows .bool :: .real .nonneg :: context) (ops.Rows .bool)) :=
    ops.total rfl
  have inner := ops.cons_pure
    (row := thresholdRow ops true (Carrier.Threshold.thresholdValue threshold)) rfl rfl rest
  have outer := ops.cons_pure
    (row := thresholdRow ops false (Carrier.Threshold.thresholdComplement threshold)) rfl rfl inner
  simpa only [thresholdCode, Core.Pure, Phrase.admitted, total_reads, ops.total (ty := .bool) rfl,
    Bool.true_and] using outer

theorem thresholdMeaning (environment : FirstOrderContext context)
    (threshold : RatIn .unitInterval) :
    FirstOrderInterpretation environment .bool (Code.flip threshold) :=
  FirstOrderInterpretation.bind (a := .real .unitInterval) FirstOrderInterpretation.uniform
    (FirstOrderInterpretation.ret rfl)

@[trust_claim] theorem threshold_kernel (environment : FirstOrderContext context)
    (threshold : RatIn .unitInterval) (input : Env base context) :
    (thresholdMeaning environment threshold).kernel input =
      RuntimeTable.measure FirstOrder.bool.space
        [(false, thresholdMass (Carrier.Threshold.thresholdComplement threshold)),
          (true, thresholdMass (Carrier.Threshold.thresholdValue threshold))] := by
  have tested : (fun point : (Ty.real .unitInterval).denote base =>
        (Val.lt .unitInterval (.var .head) (.rat .unitInterval threshold) : Val
            (.real .unitInterval :: context) .bool).eval
          base rfl (point, input)) = fun value => base.lt value.val (base.rat threshold.val) :=
    funext fun _ => by simp only [phrase_eval, Var.get, BinaryOp.eval, LiteralForm.denote]
  refine (FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval) rfl
      (thresholdMeaning environment threshold) (FirstOrderInterpretation.ret rfl) input
      (by rw [tested]; exact @threshold_measurable threshold)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply]
  simp only [phrase_eval, Var.get, BinaryOp.eval]
  exact (uniform_threshold threshold).trans (by rfl)

@[trust_claim] theorem emits_threshold (threshold : RatIn .unitInterval) :
    Walk.Emits ops (Code.flip (context := context) threshold) (thresholdCode ops threshold) := by
  refine ⟨thresholdCode_pure ops threshold, fun environment result => ?_⟩
  cases result
  refine ⟨thresholdMeaning environment threshold, fun input weight rows => ?_⟩
  have rest : Core.Pure
      (.var .head : Val (ops.Rows .bool :: .real .nonneg :: context) (ops.Rows .bool)) :=
    ops.total rfl
  have inner := ops.cons_pure
    (row := thresholdRow ops true (Carrier.Threshold.thresholdValue threshold)) rfl rfl rest
  simp only [thresholdCode, phrase_eval, Ty.share]
  rw [ops.read_cons rfl
      (show Core.Pure (thresholdRow ops false (Carrier.Threshold.thresholdComplement threshold))
        from rfl)
      inner,
    ops.read_cons rfl
      (show Core.Pure (thresholdRow ops true (Carrier.Threshold.thresholdValue threshold)) from rfl)
      rest]
  simp only [thresholdRow, phrase_eval, Var.get, BinaryOp.eval]
  rw [threshold_kernel]
  exact Walk.measure_scaled FirstOrder.bool.space weight
    [(false, thresholdMass (Carrier.Threshold.thresholdComplement threshold)),
      (true, thresholdMass (Carrier.Threshold.thresholdValue threshold))]
    (ops.read rows)

def valueSource (threshold : Val context (.real .unitInterval)) : Code context .prob .bool :=
  ch% do
    let draw ← Uniform
    return draw < threshold

def valueRow (value : Bool) (threshold : Val context (.real .unitInterval)) :
    Val (ops.Rows .bool :: .real .nonneg :: context) (.product .bool (.real .nonneg)) :=
  let weight := match value with
    | false => Meaning.Retry.Threshold.falseMass threshold
    | true => Meaning.Retry.Threshold.trueMass threshold
  let weightHere := (weight.weaken (.real .nonneg)).weaken (ops.Rows .bool)
  ch% accumulated, rows ⊢ (value, accumulated * weightHere)

theorem valueRow_pure (value : Bool) (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) : Core.Pure (valueRow ops value threshold) := by
  cases value <;>
    simpa [valueRow, Meaning.Retry.Threshold.trueMass, Meaning.Retry.Threshold.falseMass, complement,
      Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, Ty.total_step] using pure

def valueCode (threshold : Val context (.real .unitInterval)) :
    Val context (Walk.Accum ops .bool) :=
  let body := ops.cons (valueRow ops false threshold)
    (ops.cons (valueRow ops true threshold) (ch% accumulated, rows ⊢ rows))
  ch% fun (accumulated : ℝ≥0) => fun (rows : ops.Rows .bool) => body

theorem valueCode_pure (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) : Core.Pure (valueCode ops threshold) := by
  have rest : Core.Pure
      (.var .head : Val (ops.Rows .bool :: .real .nonneg :: context) (ops.Rows .bool)) :=
    ops.total rfl
  have inner := ops.cons_pure rfl (valueRow_pure ops true threshold pure) rest
  have outer := ops.cons_pure rfl (valueRow_pure ops false threshold pure) inner
  simpa only [valueCode, Core.Pure, Phrase.admitted, total_reads, ops.total (ty := .bool) rfl,
    Bool.true_and] using outer

theorem valueSource_pure (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) :
    Core.Pure (.lt .unitInterval (.var .head) (threshold.weaken (.real .unitInterval))) := by
  have lifted : Core.Pure (threshold.weaken (.real .unitInterval)) :=
    (Phrase.admitted_rename _ _).trans pure
  simpa only [Core.Pure, Phrase.admitted, Ty.total_step, Bool.true_and] using lifted

theorem valueMeaning (environment : FirstOrderContext context)
    (threshold : Val context (.real .unitInterval)) (pure : Core.Pure threshold) :
    FirstOrderInterpretation environment .bool (valueSource threshold) :=
  FirstOrderInterpretation.bind (a := .real .unitInterval) FirstOrderInterpretation.uniform
    (FirstOrderInterpretation.ret (valueSource_pure threshold pure))

@[trust_claim] theorem value_kernel (environment : FirstOrderContext context)
    (threshold : Val context (.real .unitInterval)) (pure : Core.Pure threshold)
    (input : Env base context) :
    (valueMeaning environment threshold pure).kernel input =
      RuntimeTable.measure FirstOrder.bool.space
        [(false,
            (Meaning.Retry.Threshold.falseMass threshold).eval base
              (Meaning.Retry.Threshold.falseMass_pure threshold pure)
              input),
          (true,
            (Meaning.Retry.Threshold.trueMass threshold).eval base
              (by
                simpa only [Meaning.Retry.Threshold.trueMass, Core.Pure, Phrase.admitted,
                  Bool.true_and] using pure)
              input)] := by
  have tested : (fun point : (Ty.real .unitInterval).denote base =>
        (Val.lt .unitInterval (.var .head) (threshold.weaken (.real .unitInterval))).eval base
          (valueSource_pure threshold pure) (point, input)) =
      Probability.Measure.Real.unitThreshold (threshold.eval base pure input) := by
    funext point
    simp only [phrase_eval, Var.get, BinaryOp.eval, Universe.eval_weaken]
    rfl
  refine (FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
      (valueSource_pure threshold pure) (valueMeaning environment threshold pure)
      (FirstOrderInterpretation.ret (valueSource_pure threshold pure)) input
      (by rw [tested]; exact Probability.Measure.Real.unitThreshold_measurable _)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.map_congr_function _ _ (Probability.Measure.Real.unitThreshold_measurable _)
      tested).trans
    ?_
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro test measurable
  rw [lintegral_bool, RuntimeTable.integral FirstOrder.bool.space _ test measurable]
  simp only [List.map_cons, List.map_nil, Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum,
    ENNReal.add_zero]
  rw [Meaning.Retry.Threshold.falseMass_eval threshold pure _ input,
    Meaning.Retry.Threshold.trueMass_eval threshold pure _ input]

@[trust_claim] theorem emits_value (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) :
    Walk.Emits ops (valueSource threshold) (valueCode ops threshold) := by
  refine ⟨valueCode_pure ops threshold pure, fun environment result => ?_⟩
  cases result
  refine ⟨valueMeaning environment threshold pure, fun input weight rows => ?_⟩
  have rest : Core.Pure
      (.var .head : Val (ops.Rows .bool :: .real .nonneg :: context) (ops.Rows .bool)) :=
    ops.total rfl
  have inner := ops.cons_pure rfl (valueRow_pure ops true threshold pure) rest
  simp only [valueCode, phrase_eval, Ty.share]
  rw [ops.read_cons rfl (valueRow_pure ops false threshold pure) inner,
    ops.read_cons rfl (valueRow_pure ops true threshold pure) rest]
  simp only [valueRow, phrase_eval, Var.get, BinaryOp.eval, Universe.eval_weaken]
  rw [value_kernel environment threshold pure]
  exact Walk.measure_scaled FirstOrder.bool.space weight
    [(false,
        (Meaning.Retry.Threshold.falseMass threshold).eval base
          (Meaning.Retry.Threshold.falseMass_pure threshold pure)
          input),
      (true,
        (Meaning.Retry.Threshold.trueMass threshold).eval base
          (by
            simpa only [Meaning.Retry.Threshold.trueMass, Core.Pure, Phrase.admitted,
              Bool.true_and] using pure)
          input)]
    (ops.read rows)

def aboveSource (threshold : Val context (.real .unitInterval)) : Code context .prob .bool :=
  ch% do
    let draw ← Uniform
    return threshold < draw

def aboveRow (value : Bool) (threshold : Val context (.real .unitInterval)) :
    Val (ops.Rows .bool :: .real .nonneg :: context) (.product .bool (.real .nonneg)) :=
  let weight := match value with
    | false => Meaning.Retry.Threshold.trueMass threshold
    | true => Meaning.Retry.Threshold.falseMass threshold
  let weightHere := (weight.weaken (.real .nonneg)).weaken (ops.Rows .bool)
  ch% accumulated, rows ⊢ (value, accumulated * weightHere)

theorem aboveRow_pure (value : Bool) (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) : Core.Pure (aboveRow ops value threshold) := by
  cases value <;>
    simpa [aboveRow, Meaning.Retry.Threshold.trueMass, Meaning.Retry.Threshold.falseMass, complement,
      Core.Pure, Phrase.admitted, Phrase.weaken, Phrase.admitted_rename, Ty.total_step] using pure

def aboveCode (threshold : Val context (.real .unitInterval)) :
    Val context (Walk.Accum ops .bool) :=
  let body := ops.cons (aboveRow ops false threshold)
    (ops.cons (aboveRow ops true threshold) (ch% accumulated, rows ⊢ rows))
  ch% fun (accumulated : ℝ≥0) => fun (rows : ops.Rows .bool) => body

theorem aboveCode_pure (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) : Core.Pure (aboveCode ops threshold) := by
  have rest : Core.Pure
      (.var .head : Val (ops.Rows .bool :: .real .nonneg :: context) (ops.Rows .bool)) :=
    ops.total rfl
  have inner := ops.cons_pure rfl (aboveRow_pure ops true threshold pure) rest
  have outer := ops.cons_pure rfl (aboveRow_pure ops false threshold pure) inner
  simpa only [aboveCode, Core.Pure, Phrase.admitted, total_reads, ops.total (ty := .bool) rfl,
    Bool.true_and] using outer

theorem aboveSource_pure (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) :
    Core.Pure (.lt .unitInterval (threshold.weaken (.real .unitInterval)) (.var .head)) := by
  have lifted : Core.Pure (threshold.weaken (.real .unitInterval)) :=
    (Phrase.admitted_rename _ _).trans pure
  simpa only [Core.Pure, Phrase.admitted, Ty.total_step, Bool.true_and, Bool.and_true]
    using lifted

theorem aboveMeaning (environment : FirstOrderContext context)
    (threshold : Val context (.real .unitInterval)) (pure : Core.Pure threshold) :
    FirstOrderInterpretation environment .bool (aboveSource threshold) :=
  FirstOrderInterpretation.bind (a := .real .unitInterval) FirstOrderInterpretation.uniform
    (FirstOrderInterpretation.ret (aboveSource_pure threshold pure))

@[trust_claim] theorem above_kernel (environment : FirstOrderContext context)
    (threshold : Val context (.real .unitInterval)) (pure : Core.Pure threshold)
    (input : Env base context) :
    (aboveMeaning environment threshold pure).kernel input =
      RuntimeTable.measure FirstOrder.bool.space
        [(false,
            (Meaning.Retry.Threshold.trueMass threshold).eval base
              (by
                simpa only [Meaning.Retry.Threshold.trueMass, Core.Pure, Phrase.admitted,
                  Bool.true_and] using pure)
              input),
          (true,
            (Meaning.Retry.Threshold.falseMass threshold).eval base
              (Meaning.Retry.Threshold.falseMass_pure threshold pure)
              input)] := by
  have tested : (fun point : (Ty.real .unitInterval).denote base =>
        (Val.lt .unitInterval (threshold.weaken (.real .unitInterval)) (.var .head)).eval base
          (aboveSource_pure threshold pure) (point, input)) =
      Probability.Measure.Real.unitAbove (threshold.eval base pure input) := by
    funext point
    simp only [phrase_eval, Var.get, BinaryOp.eval, Universe.eval_weaken]
    rfl
  refine (FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
      (aboveSource_pure threshold pure) (aboveMeaning environment threshold pure)
      (FirstOrderInterpretation.ret (aboveSource_pure threshold pure)) input
      (by rw [tested]; exact Probability.Measure.Real.unitAbove_measurable _)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.map_congr_function _ _ (Probability.Measure.Real.unitAbove_measurable _)
      tested).trans
    ?_
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro test measurable
  rw [lintegral_bool, RuntimeTable.integral FirstOrder.bool.space _ test measurable]
  simp only [List.map_cons, List.map_nil, Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum,
    ENNReal.add_zero]
  rw [Meaning.Retry.Threshold.trueMass_eval threshold pure _ input,
    Meaning.Retry.Threshold.falseMass_eval threshold pure _ input,
    Probability.Measure.Real.uniform01_above_false_swap,
    Probability.Measure.Real.uniform01_above_true_swap]

@[trust_claim] theorem emits_above (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) :
    Walk.Emits ops (aboveSource threshold) (aboveCode ops threshold) := by
  refine ⟨aboveCode_pure ops threshold pure, fun environment result => ?_⟩
  cases result
  refine ⟨aboveMeaning environment threshold pure, fun input weight rows => ?_⟩
  have rest : Core.Pure
      (.var .head : Val (ops.Rows .bool :: .real .nonneg :: context) (ops.Rows .bool)) :=
    ops.total rfl
  have inner := ops.cons_pure rfl (aboveRow_pure ops true threshold pure) rest
  simp only [aboveCode, phrase_eval, Ty.share]
  rw [ops.read_cons rfl (aboveRow_pure ops false threshold pure) inner,
    ops.read_cons rfl (aboveRow_pure ops true threshold pure) rest]
  simp only [aboveRow, phrase_eval, Var.get, BinaryOp.eval, Universe.eval_weaken]
  rw [above_kernel environment threshold pure]
  exact Walk.measure_scaled FirstOrder.bool.space weight
    [(false,
        (Meaning.Retry.Threshold.trueMass threshold).eval base
          (by
            simpa only [Meaning.Retry.Threshold.trueMass, Core.Pure, Phrase.admitted,
              Bool.true_and] using pure)
          input),
      (true,
        (Meaning.Retry.Threshold.falseMass threshold).eval base
          (Meaning.Retry.Threshold.falseMass_pure threshold pure)
          input)]
    (ops.read rows)

noncomputable def comparisonMap (above : Bool) (threshold : (Ty.real .unitInterval).denote base) :
    (Ty.real .unitInterval).denote base → Bool :=
  match above with
  | false => Probability.Measure.Real.unitThreshold threshold
  | true => Probability.Measure.Real.unitAbove threshold

theorem comparisonMap_measurable (above : Bool) (threshold : (Ty.real .unitInterval).denote base) :
    MeasurableMap (FirstOrder.real .unitInterval).space FirstOrder.bool.space
      (comparisonMap above threshold) := by
  cases above
  · exact Probability.Measure.Real.unitThreshold_measurable _
  · exact Probability.Measure.Real.unitAbove_measurable _

def comparisonOf (above : Bool) (threshold : Val (.real .unitInterval :: context) (.real .unitInterval)) :
    Val (.real .unitInterval :: context) .bool :=
  match above with
  | false => ch% sample ⊢ sample < threshold
  | true => ch% sample ⊢ threshold < sample

def comparisonSource (above : Bool) (threshold : Val context (.real .unitInterval)) :
    Code context .prob .bool :=
  match above with
  | false => valueSource threshold
  | true => aboveSource threshold

def comparisonCode (above : Bool) (threshold : Val context (.real .unitInterval)) :
    Val context (Walk.Accum ops .bool) :=
  match above with
  | false => valueCode ops threshold
  | true => aboveCode ops threshold

theorem emits_comparison (above : Bool) (threshold : Val context (.real .unitInterval))
    (pure : Core.Pure threshold) :
    Walk.Emits ops (comparisonSource above threshold) (comparisonCode ops above threshold) := by
  cases above
  · exact emits_value ops threshold pure
  · exact emits_above ops threshold pure

theorem comparison_kernel (environment : FirstOrderContext context) (above : Bool)
    (threshold : Val context (.real .unitInterval)) (pure : Core.Pure threshold)
    (meaning : FirstOrderInterpretation environment .bool (comparisonSource above threshold))
    (input : Env base context) :
    meaning.kernel input =
      uniform01.map (comparisonMap above (threshold.eval base pure input))
        (comparisonMap_measurable above _) := by
  cases above
  · have tested : (fun point : (Ty.real .unitInterval).denote base =>
          (Val.lt .unitInterval (.var .head) (threshold.weaken (.real .unitInterval))).eval base
            (valueSource_pure threshold pure) (point, input)) =
        comparisonMap false (threshold.eval base pure input) := by
      funext point
      simp only [phrase_eval, Var.get, BinaryOp.eval, Universe.eval_weaken]
      rfl
    refine (FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
        (valueSource_pure threshold pure) meaning
        (FirstOrderInterpretation.ret (valueSource_pure threshold pure)) input
        (by rw [tested]; exact comparisonMap_measurable false _)).trans ?_
    rw [FirstOrderInterpretation.kernel_uniform_apply]
    exact Measure.map_congr_function _ _ (comparisonMap_measurable false _) tested
  · have tested : (fun point : (Ty.real .unitInterval).denote base =>
          (Val.lt .unitInterval (threshold.weaken (.real .unitInterval)) (.var .head)).eval base
            (aboveSource_pure threshold pure) (point, input)) =
        comparisonMap true (threshold.eval base pure input) := by
      funext point
      simp only [phrase_eval, Var.get, BinaryOp.eval, Universe.eval_weaken]
      rfl
    refine (FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
        (aboveSource_pure threshold pure) meaning
        (FirstOrderInterpretation.ret (aboveSource_pure threshold pure)) input
        (by rw [tested]; exact comparisonMap_measurable true _)).trans ?_
    rw [FirstOrderInterpretation.kernel_uniform_apply]
    exact Measure.map_congr_function _ _ (comparisonMap_measurable true _) tested

structure ThresholdPushforward {ty : Ty} (value : Val (.real .unitInterval :: context) ty) where
  threshold : Val context (.real .unitInterval)
  above : Bool
  mapping : Val (.bool :: context) ty
  thresholdPure : Core.Pure threshold
  mappingPure : Core.Pure mapping
  pure : Core.Pure value
  factor : ∀ (input : Env base context) (point : (Ty.real .unitInterval).denote base),
    value.eval base pure (point, input) =
      mapping.eval base mappingPure
        (comparisonMap above (threshold.eval base thresholdPure input) point, input)

def ThresholdPushforward.unary {operand result : Ty}
    {value : Val (.real .unitInterval :: context) operand}
    (site : ThresholdPushforward value) (op : UnaryOp operand result) :
    ThresholdPushforward (.unary op value) where
  threshold := site.threshold
  above := site.above
  mapping := .unary op site.mapping
  thresholdPure := site.thresholdPure
  mappingPure := site.mappingPure
  pure := site.pure
  factor input point := by simp only [phrase_eval, site.factor input point]

def ThresholdPushforward.code {ty : Ty} {value : Val (.real .unitInterval :: context) ty}
    (site : ThresholdPushforward value) : Val context (Walk.Accum ops ty) :=
  Walk.bindCode ops (Walk.retCode ops site.mapping) (comparisonCode ops site.above site.threshold)

@[trust_claim] theorem ThresholdPushforward.emits {ty : Ty}
    {value : Val (.real .unitInterval :: context) ty} (site : ThresholdPushforward value)
    (total : ty.total = true) : Walk.Emits ops (.bind Uniform (.ret value)) (site.code ops) := by
  have composed := Walk.emits_bind ops FirstOrder.bool total
    (emits_comparison ops site.above site.threshold site.thresholdPure)
    (Walk.emits_ret ops total site.mappingPure)
  refine ⟨composed.pure, fun environment result => ?_⟩
  obtain ⟨mapped, law⟩ := composed.sound environment result
  let direct : FirstOrderInterpretation environment result (.bind Uniform (.ret value)) :=
    FirstOrderInterpretation.bind (a := .real .unitInterval) FirstOrderInterpretation.uniform
      (.ret site.pure)
  refine ⟨direct, fun input weight rows => ?_⟩
  have mappingMeasurable : MeasurableMap FirstOrder.bool.space result.space
      (fun point => site.mapping.eval base site.mappingPure (point, input)) :=
    MeasurableMap.from_discrete _ _
  have comparisonMeasurable : MeasurableMap (FirstOrder.real .unitInterval).space
      FirstOrder.bool.space
      (comparisonMap site.above (site.threshold.eval base site.thresholdPure input)) :=
    comparisonMap_measurable site.above _
  have directMeasurable : MeasurableMap (FirstOrder.real .unitInterval).space result.space
      (fun point => value.eval base site.pure (point, input)) := by
    have equal := funext (site.factor input)
    rw [equal]
    intro set measurable
    exact comparisonMeasurable (mappingMeasurable measurable)
  have directKernel := FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval) site.pure
    direct (FirstOrderInterpretation.ret site.pure) input directMeasurable
  have mappedKernel := FirstOrderInterpretation.kernel_bind_ret .bool site.mappingPure mapped
    (FirstOrderInterpretation.ret site.mappingPure) input mappingMeasurable
  have sourceKernel := comparison_kernel environment site.above site.threshold site.thresholdPure
    (mapped.source (a := .bool)) input
  have sameKernel : direct.kernel input = mapped.kernel input := by
    rw [directKernel, mappedKernel, sourceKernel]
    simp only [FirstOrderInterpretation.kernel_uniform_apply]
    refine Eq.trans ?_
      (Measure.map_comp _ _ _ comparisonMeasurable mappingMeasurable).symm
    exact Measure.map_congr_function _ _ _ (funext (site.factor input))
  rw [sameKernel]
  exact law input weight rows

def thresholdChoice? {ty : Ty} (above : Bool)
    (threshold : Val (.real .unitInterval :: context) (.real .unitInterval))
    (onTrue onFalse : Val (.real .unitInterval :: context) ty) :
    Option (ThresholdPushforward (.ite (comparisonOf above threshold) onTrue onFalse)) :=
  match thresholdFound : PartialRenaming.dropHead? threshold, trueFound : PartialRenaming.dropHead? onTrue, falseFound : PartialRenaming.dropHead? onFalse with
  | some boundary, some yes, some no =>
      let mapping : Val (.bool :: context) ty := ch% choice ⊢ if choice then yes else no
      if thresholdPure : Core.Pure boundary then
        if mappingPure : Core.Pure mapping then
          if pure : Core.Pure (.ite (comparisonOf above threshold) onTrue onFalse) then
            some ⟨boundary, above, mapping, thresholdPure, mappingPure, pure, by
              intro input point
              have thresholdRestored := PartialRenaming.weaken_of_dropHead? thresholdFound
              have trueRestored := PartialRenaming.weaken_of_dropHead? trueFound
              have falseRestored := PartialRenaming.weaken_of_dropHead? falseFound
              cases thresholdRestored
              cases trueRestored
              cases falseRestored
              cases above <;>
                simp only [comparisonOf, comparisonMap, mapping, phrase_eval, Var.get,
                  BinaryOp.eval, Universe.eval_weaken, Phrase.eval_rename, JDen.comap,
                  Renaming.eval_weaken] <;>
                rfl⟩
          else none
        else none
      else none
  | _, _, _ => none

def thresholdPushforward? {ty : Ty} (value : Val (.real .unitInterval :: context) ty) :
    Option (ThresholdPushforward value) := visit value
where
  visit : {scope : Ctx} → {kind : Judgment} → (v : Phrase scope kind) →
      Option (match scope, kind, v with
        | .real .unitInterval :: _, .val _, item => ThresholdPushforward item
        | _, _, _ => Empty)
    | .real .unitInterval :: _, _, .ite (.lt .unitInterval (.var .head) threshold) yes no =>
        thresholdChoice? false threshold yes no
    | .real .unitInterval :: _, _, .ite (.lt .unitInterval threshold (.var .head)) yes no =>
        thresholdChoice? true threshold yes no
    | .real .unitInterval :: _, _, .unary op v => (visit v).map (·.unary op)
    | _, _, _ => none

theorem total_of_all : {scope : Ctx} → {ty : Ty} → Var scope ty →
    scope.all Ty.total = true → ty.total = true
  | _, _, .head, covered => by
      simp only [List.all_cons, Bool.and_eq_true] at covered
      exact covered.1
  | _, _, .tail boundVar, covered => total_of_all boundVar (by
      simp only [List.all_cons, Bool.and_eq_true] at covered
      exact covered.2)

theorem single_pure {scope : Ctx} {bound : Ty} (value : Val scope bound) (valuePure : Core.Pure value)
    (covered : scope.all Ty.total = true) :
    ∀ {ty : Ty} (boundVar : Var (bound :: scope) ty),
      Core.Pure (Substitution.single value boundVar)
  | _, .head => valuePure
  | _, .tail boundVar => total_of_all boundVar covered

@[trust_claim] theorem emits_letBody {first bound ty : Ty} {left : Grade}
    {source : Code context left first} (sourceOrder : FirstOrder first) (letOrder : FirstOrder bound)
    {value : Val (first :: context) bound} {body : Val (bound :: first :: context) ty}
    (valuePure : Core.Pure value) (bodyPure : Core.Pure body)
    (covered : (first :: context).all Ty.total = true)
    (substitutedPure : Core.Pure (body.subst (Substitution.single value)))
    {code : Val context (Walk.Accum ops ty)}
    (emits : Walk.Emits ops (.bind source (.ret (body.subst (Substitution.single value)))) code) :
    Walk.Emits ops (.bind source (.bind (.ret value) (.ret body))) code := by
  refine ⟨emits.pure, fun environment result => ?_⟩
  obtain ⟨mapped, law⟩ := emits.sound environment result
  have letMeaning : FirstOrderInterpretation (FirstOrderContext.cons sourceOrder environment) result
      (.bind (.ret value) (.ret body)) :=
    FirstOrderInterpretation.bind (a := letOrder) (FirstOrderInterpretation.ret valuePure)
      (FirstOrderInterpretation.ret bodyPure)
  have substitutedMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons sourceOrder environment) result
      (.ret (body.subst (Substitution.single value))) :=
    FirstOrderInterpretation.ret substitutedPure
  have bodies : letMeaning.kernel = substitutedMeaning.kernel := by
    apply Kernel.ext
    intro point
    rw [FirstOrderInterpretation.kernel_ret_bind letOrder valuePure letMeaning
        (FirstOrderInterpretation.ret bodyPure) point,
      FirstOrderInterpretation.kernel_ret_eval bodyPure,
      FirstOrderInterpretation.kernel_ret_eval substitutedPure,
      Meaning.Measurable.Substitution.eval_subst_pure bodyPure (Substitution.single value)
        (single_pure value valuePure covered) substitutedPure point,
      Substitution.eval_single base value valuePure]
  refine ⟨(mapped.source (a := sourceOrder)).bind letMeaning, fun input weight rows => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind (mapped.source (a := sourceOrder)) letMeaning input,
    bodies, ← FirstOrderInterpretation.kernel_bind_apply sourceOrder mapped substitutedMeaning input]
  exact law input weight rows

def thresholdBind {first ty : Ty} {left right : Grade} (source : Code context left first)
    (body : Code (first :: context) right ty) (emitted : Walk.Result ops source)
    (following : Walk.Result ops body) : Walk.Result ops (.bind source body) :=
  match source, body with
  | .prim .uniform .argsNil, .ret (.lt .unitInterval (.var .head) (.rat .unitInterval threshold)) =>
      .ok ⟨_, emits_threshold ops threshold⟩
  | .prim .uniform .argsNil, .ret (.lt .unitInterval (.var .head) threshold) =>
      match dropped : PartialRenaming.dropHead? threshold with
      | none => Walk.rowsBind ops emitted following
      | some bound =>
          if pure : Core.Pure bound then
            .ok ⟨valueCode ops bound, by
              have restored := PartialRenaming.weaken_of_dropHead? dropped
              simpa only [valueSource, Phrase.weaken, restored, Uniform, Prim.grade,
                Grade.join] using emits_value ops bound pure⟩
          else .error (.impure "uniform threshold")
  | .prim .uniform .argsNil, .ret (.lt .unitInterval threshold (.var .head)) =>
      match dropped : PartialRenaming.dropHead? threshold with
      | none => Walk.rowsBind ops emitted following
      | some bound =>
          if pure : Core.Pure bound then
            .ok ⟨aboveCode ops bound, by
              have restored := PartialRenaming.weaken_of_dropHead? dropped
              simpa only [aboveSource, Phrase.weaken, restored, Uniform, Prim.grade,
                Grade.join] using emits_above ops bound pure⟩
          else .error (.impure "uniform threshold")
  | .prim .uniform .argsNil, .ret value =>
      match thresholdPushforward? value with
      | some site =>
          if total : ty.total = true then .ok ⟨_, site.emits ops total⟩
          else .error (.notTotal "uniform pushforward" ty)
      | none => Walk.rowsBind ops emitted following
  | _, _ => Walk.rowsBind ops emitted following

def thresholdAlgebra : Phrase.Algebra (Walk.Motive ops) :=
  { Walk.algebra ops with
    bind := fun source body emitted following => thresholdBind ops source body emitted following }

def emitThreshold {grade : Grade} {ty : Ty} (source : Code context grade ty) :
    Walk.Result ops source :=
  Phrase.walk (thresholdAlgebra ops) source

instance (priority := 500) {grade : Grade} {ty : Ty} (source : Code context grade ty) :
    Walk.Emitted ops source := ⟨emitThreshold ops source⟩

instance (priority := default + 1) {first ty : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right ty}
    [emitted : Walk.Emitted ops source] [following : Walk.Emitted ops body] :
    Walk.Emitted ops (.bind source body) :=
  ⟨thresholdBind ops source body emitted.result following.result⟩

end RePPL.Inference.Exact.Enumerate.Threshold
