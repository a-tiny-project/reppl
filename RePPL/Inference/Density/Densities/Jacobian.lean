module
public import RePPL.Ch.Carrier.Stock.Real
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Deterministic
public import Probability.Measure.Real.Scale
public import Probability.Measure.Real.Affine
public import Probability.Measure.Real.Finiteness
public import Probability.Measure.Kernel.Product
public import Probability.Measure.Kernel.Measurable
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Jacobian

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space

variable {α : Type} {context : Ctx} (environment : FirstOrderContext context)
  (encode : α → Env base context)

section Map

variable {input output : Ty} (inputType : FirstOrder input) (outputType : FirstOrder output)

@[implicit_reducible] def churchMapSubject :
    Core.Answer.Subject (α → input.denote base → output.denote base) where
  Source := (context, input) ⊢ output
  denotes map function :=
    ∃ evidence : ValueEvidence (FirstOrderContext.cons inputType environment) outputType map,
      ∀ parameter value,
        map.eval base evidence.pure (value, encode parameter) = function parameter value
  functional := fun ⟨_, left⟩ ⟨_, right⟩ =>
    funext fun parameter =>
      funext fun value => (left parameter value).symm.trans (right parameter value)

@[implicit_reducible] def jacobianRequest {β γ : Type} {inputSpace : Space β}
    {outputSpace : Space γ} (delivery : Core.Request.Interface (α → β → ENNReal))
    (reference : α → Measure inputSpace) (reference' : α → Measure outputSpace) :
    Core.Request (α → β → γ) :=
  Core.Request.request delivery fun map jacobian =>
    ∀ parameter (function : γ → ENNReal),
      ENNRealMeasurable outputSpace function →
        lintegral (reference parameter)
            (fun value => ENNReal.mul (jacobian parameter value) (function (map parameter value))) =
          lintegral (reference' parameter) function

abbrev JacobianAnswer (map : (context, input) ⊢ output) (reference : α → Measure inputType.space)
    (reference' : α → Measure outputType.space) :=
  Core.Answer (churchMapSubject environment encode inputType outputType)
    (jacobianRequest (Exact.Plan.churchDensityFamily environment inputType encode) reference
      reference')
    map

variable {environment encode inputType outputType}

@[macro_inline] def JacobianAnswer.ofChange {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (evidence : ValueEvidence (FirstOrderContext.cons inputType environment) outputType map)
    (exhibit : Exact.Plan.ChurchValue (FirstOrderContext.cons inputType environment)
      (.real .nonneg))
    (change : ∀ parameter (function : output.denote base → ENNReal),
      ENNRealMeasurable outputType.space function →
        lintegral (reference parameter) (fun value =>
            ENNReal.mul (.finite (exhibit.eval (value, encode parameter)))
              (function (map.eval base evidence.pure (value, encode parameter)))) =
          lintegral (reference' parameter) function) :
    JacobianAnswer environment encode inputType outputType map reference reference' where
  exhibit := exhibit
  holds := ⟨_, _, ⟨evidence, fun _ _ => rfl⟩, change, fun _ _ => rfl⟩

theorem JacobianAnswer.change {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (answer : JacobianAnswer environment encode inputType outputType map reference reference')
    (pure : Pure map) (parameter : α) (function : output.denote base → ENNReal)
    (measurable : ENNRealMeasurable outputType.space function) :
    lintegral (reference parameter) (fun value =>
        ENNReal.mul (.finite (answer.exhibit.eval (value, encode parameter)))
          (function (map.eval base pure (value, encode parameter)))) =
      lintegral (reference' parameter) function := by
  obtain ⟨target, witness, ⟨_, denotes⟩, satisfies, realizes⟩ := answer.holds
  have jacobian : witness =
      fun parameter value => ENNReal.finite (answer.exhibit.eval (value, encode parameter)) :=
    funext fun parameter => funext fun value => (realizes parameter value).symm
  have mapped : target = fun parameter value => map.eval base pure (value, encode parameter) :=
    funext fun parameter => funext fun value => (denotes parameter value).symm
  subst jacobian mapped
  exact satisfies parameter function measurable

theorem JacobianAnswer.pure {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (answer : JacobianAnswer environment encode inputType outputType map reference reference') :
    Pure map :=
  let ⟨_, _, ⟨evidence, _⟩, _⟩ := answer.holds
  evidence.pure

theorem JacobianAnswer.valueMeasurable {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (answer : JacobianAnswer environment encode inputType outputType map reference reference') :
    ValueMeasurable (FirstOrderContext.cons inputType environment) outputType map answer.pure :=
  let ⟨_, _, ⟨evidence, _⟩, _⟩ := answer.holds
  evidence.measurable

theorem weaken_eval {bound ty : Ty} {scope : Ctx} {map : scope ⊢ ty}
    (weakenedPure : Pure (map.weaken bound)) (pure : Pure map) (value : bound.denote base)
    (rest : Env base scope) :
    (map.weaken bound).eval base weakenedPure (value, rest) = map.eval base pure rest := by
  simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]

end Map

noncomputable def lawSFinite {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {program : Code context grade ty}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (parameter : α) :
    Measure.SFinite ((meaning.kernel.precomp encode measurable) parameter) :=
  (meaning.kernel_isSFinite.precomp encode measurable).measure parameter

theorem literal_one : ENNReal.finite (NNReal.ofRat 1 (by decide)) = ENNReal.one :=
  congrArg ENNReal.finite NNReal.ofRat_one

theorem ofRat_positive {factor : Rat} (positive : 0 < factor) :
    lt zero (selection.ofRat factor) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 factor).mpr positive

theorem ofRat_ne_zero_of_positive {factor : Rat} (positive : 0 < factor) :
    selection.ofRat factor ≠ zero :=
  fun vanishes => lt_irrefl zero (vanishes ▸ ofRat_positive positive)

theorem neg_positive {factor : Rat} (negative : factor < 0) : 0 < -factor := Rat.neg_lt_neg negative

theorem literal_scaleJacobian {factor : Rat} (positive : 0 < factor) :
    ENNReal.finite (NNReal.ofRat factor (Rat.le_of_lt positive)) =
      scaleJacobian (selection.ofRat factor) := by
  rw [scaleJacobian_of_positive (ofRat_positive positive),
    ENNReal.ofReal_of_nonnegative (ofRat_positive positive).1]
  rfl

theorem literal_scaleJacobian_negative {factor : Rat} (negative : factor < 0) :
    ENNReal.finite (NNReal.ofRat (-factor) (Rat.le_of_lt (neg_positive negative))) =
      scaleJacobian (selection.ofRat factor) := by
  have flipped : lt (selection.ofRat factor) zero := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff factor 0).mpr negative
  have reflected := ofRat_positive (neg_positive negative)
  rw [scaleJacobian_of_negative flipped, ← ofRat_neg, ENNReal.ofReal_of_nonnegative reflected.1]
  rfl

theorem ofRat_ne_zero_of_negative {factor : Rat} (negative : factor < 0) :
    selection.ofRat factor ≠ zero := fun vanishes => by
  have flipped : lt (selection.ofRat factor) zero := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff factor 0).mpr negative
  rw [vanishes] at flipped
  exact lt_irrefl zero flipped

theorem finite_positiveToNNReal (value : base.Refined .positive) :
    ENNReal.finite ((UnaryOp.eval base (.widen (e := .nonneg) rfl) value)) =
      ENNReal.ofReal value.val :=
  (ENNReal.ofReal_of_nonnegative value.property.1).symm

def lineValue (value : Carrier) : base.Refined .all := ⟨value, trivial⟩

theorem lineValue_measurable : MeasurableMap borel (FirstOrder.real .all).space lineValue :=
  subtype_measurable (MeasurableMap.identity borel)

theorem lintegral_realStock {function : base.Refined .all → ENNReal}
    (measurable : ENNRealMeasurable (FirstOrder.real .all).space function) :
    lintegral Carrier.Stock.Real.real.measure function =
      lintegral volume (fun value => function (lineValue value)) := by
  have mapped := lintegral_map Carrier.Stock.Real.real.measure
    (Carrier.Stock.Real.refinedInclusion .all).function
    (Carrier.Stock.Real.refinedInclusion .all).measurable (measurable.comp lineValue_measurable)
  rw [Carrier.Stock.Real.real_map] at mapped
  exact mapped.symm

theorem lineScale_measurable (factor : base.Refined .all) :
    MeasurableMap (FirstOrder.real .all).space (FirstOrder.real .all).space
      (BinaryOp.eval base (.mul rfl) factor) :=
  MeasurableMap.comp (binary_eval_measurable (.mul rfl) (.real .all) (.real .all) (.real .all))
    (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))

theorem lintegral_realStock_scale (factor : base.Refined .all) (nonzero : factor.val ≠ zero)
    {function : base.Refined .all → ENNReal}
    (measurable : ENNRealMeasurable (FirstOrder.real .all).space function) :
    lintegral Carrier.Stock.Real.real.measure (fun value =>
        ENNReal.mul (scaleJacobian factor.val)
          (function (BinaryOp.eval base (.mul rfl) factor value))) =
      lintegral Carrier.Stock.Real.real.measure function := by
  rw [lintegral_realStock (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
      (measurable.comp (lineScale_measurable factor))),
    lintegral_realStock measurable]
  exact lintegral_volume_scale_jacobian factor.val nonzero (measurable.comp lineValue_measurable)

theorem lineAddLeft_measurable (shift : base.Refined .all) :
    MeasurableMap (FirstOrder.real .all).space (FirstOrder.real .all).space
      (BinaryOp.eval base (.add rfl) shift) :=
  MeasurableMap.comp (binary_eval_measurable (.add rfl) (.real .all) (.real .all) (.real .all))
    (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))

theorem lineAddRight_measurable (shift : base.Refined .all) :
    MeasurableMap (FirstOrder.real .all).space (FirstOrder.real .all).space
      (fun value => BinaryOp.eval base (.add rfl) value shift) :=
  MeasurableMap.comp (binary_eval_measurable (.add rfl) (.real .all) (.real .all) (.real .all))
    (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))

theorem lintegral_realStock_translate (shift : base.Refined .all)
    {function : base.Refined .all → ENNReal}
    (measurable : ENNRealMeasurable (FirstOrder.real .all).space function) :
    lintegral Carrier.Stock.Real.real.measure
        (fun value => function (BinaryOp.eval base (.add rfl) shift value)) =
      lintegral Carrier.Stock.Real.real.measure function := by
  rw [lintegral_realStock (measurable.comp (lineAddLeft_measurable shift)),
    lintegral_realStock measurable]
  exact lintegral_volume_translate shift.val (measurable.comp lineValue_measurable)

theorem lintegral_realStock_translate_right (shift : base.Refined .all)
    {function : base.Refined .all → ENNReal}
    (measurable : ENNRealMeasurable (FirstOrder.real .all).space function) :
    lintegral Carrier.Stock.Real.real.measure
        (fun value => function (BinaryOp.eval base (.add rfl) value shift)) =
      lintegral Carrier.Stock.Real.real.measure function := by
  refine (lintegral_congr _ fun value => ?_).trans (lintegral_realStock_translate shift measurable)
  exact congrArg function (Subtype.ext (add_comm value.val shift.val))

theorem lintegral_realStock_neg {function : base.Refined .all → ENNReal}
    (measurable : ENNRealMeasurable (FirstOrder.real .all).space function) :
    lintegral Carrier.Stock.Real.real.measure
        (fun value => function (UnaryOp.eval base .neg value)) =
      lintegral Carrier.Stock.Real.real.measure function := by
  rw [lintegral_realStock (measurable.comp (unary_eval_measurable .neg (.real .all) (.real .all))),
    lintegral_realStock measurable]
  exact lintegral_volume_neg (measurable.comp lineValue_measurable)

section Line

variable {environment encode}

noncomputable abbrev lebesgueAt : α → Measure (FirstOrder.real .all).space :=
  fun _ => Carrier.Stock.Real.real.measure

def oneValue {bound : Ctx} (boundEnvironment : FirstOrderContext bound) :
    Exact.Plan.ChurchValue boundEnvironment (.real .nonneg) :=
  ⟨ch% 1, ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) ⟨1, by decide⟩⟩⟩

@[macro_inline] def jacobianIdentity {input : Ty} {inputType : FirstOrder input}
    (reference : α → Measure inputType.space) :
    JacobianAnswer environment encode inputType inputType (.var .head) reference reference :=
  .ofChange ⟨_, ValueMeasurable.var _ .head⟩ (oneValue _) fun _ _ _ => lintegral_congr _ fun _ => by
    simp only [Exact.Plan.ChurchValue.eval, oneValue, phrase_eval, Var.get]
    exact (congrArg (ENNReal.mul · _) literal_one).trans (ENNReal.one_mul _)

@[implicit_reducible] def weakenValue {scope : Ctx} {scopeEnvironment : FirstOrderContext scope}
    {ty : Ty} {result : FirstOrder ty} {value : scope ⊢ ty}
    (evidence : ValueEvidence scopeEnvironment result value) {bound : Ty}
    (boundType : FirstOrder bound) :
    ValueEvidence (FirstOrderContext.cons boundType scopeEnvironment) result (value.weaken bound) :=
  ((⟨value, evidence⟩ : Exact.Plan.ChurchValue scopeEnvironment result).weaken
    boundType).evidence

@[macro_inline] def jacobianScaleWith {factor : context ⊢ (.real .all)}
    (factorEvidence : ValueEvidence environment (FirstOrder.real .all) factor)
    (exhibit : Exact.Plan.ChurchValue (FirstOrderContext.cons (FirstOrder.real .all) environment)
      (.real .nonneg))
    (agrees : ∀ parameter value,
      ENNReal.finite (exhibit.eval (value, encode parameter)) =
        scaleJacobian (factor.eval base factorEvidence.pure (encode parameter)).val)
    (nonzero : ∀ parameter, (factor.eval base factorEvidence.pure (encode parameter)).val ≠ zero) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.mul rfl (factor.weaken (.real .all)) (.var .head)) lebesgueAt lebesgueAt :=
  .ofChange
    ⟨_,
      ValueMeasurable.binary (.mul rfl)
        (weakenValue factorEvidence (FirstOrder.real .all)).measurable
        (ValueMeasurable.var _ .head)⟩
    exhibit fun parameter function measurable => by
      refine (lintegral_congr _ fun value => ?_).trans
        (lintegral_realStock_scale _ (nonzero parameter) measurable)
      simp only [phrase_eval, Var.get]
      show ENNReal.mul _
          (function (BinaryOp.eval base (.mul rfl)
            ((factor.weaken (.real .all)).eval base
              (weakenValue factorEvidence (FirstOrder.real .all)).pure (value, encode parameter))
            value)) = _
      rw [agrees, weaken_eval _ factorEvidence.pure]

@[macro_inline] def jacobianScale (factor : Rat) (positive : 0 < factor) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.mul rfl (.rat .all ⟨factor, rfl⟩) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianScaleWith (factor := (ch% factor : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨factor, rfl⟩⟩
    ⟨ch% (⟨factor, decide_eq_true (Rat.le_of_lt positive)⟩ : RatIn .nonneg),
      ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) _⟩⟩
    (fun _ _ => by
      simp only [Exact.Plan.ChurchValue.eval, phrase_eval]; exact literal_scaleJacobian positive)
    (fun _ => by simp only [phrase_eval]; exact ofRat_ne_zero_of_positive positive)

@[macro_inline] def jacobianScaleNegative (factor : Rat) (negative : factor < 0) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.mul rfl (.rat .all ⟨factor, rfl⟩) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianScaleWith (factor := (ch% factor : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨factor, rfl⟩⟩
    ⟨ch% (⟨-factor, decide_eq_true (Rat.le_of_lt (neg_positive negative))⟩ : RatIn .nonneg),
      ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) _⟩⟩
    (fun _ _ => by
      simp only [Exact.Plan.ChurchValue.eval, phrase_eval]
      exact literal_scaleJacobian_negative negative)
    (fun _ => by simp only [phrase_eval]; exact ofRat_ne_zero_of_negative negative)

@[implicit_reducible] def positiveExhibit {factor : context ⊢ (.real .positive)}
    (factorEvidence : ValueEvidence environment (FirstOrder.real .positive) factor) {input : Ty}
    (inputType : FirstOrder input) :
    Exact.Plan.ChurchValue (FirstOrderContext.cons inputType environment) (.real .nonneg) :=
  ⟨ch% toNNReal (factor.weaken input),
    ⟨_,
      ValueMeasurable.unary (.widen (e := .nonneg) rfl)
        (weakenValue factorEvidence inputType).measurable⟩⟩

theorem positiveExhibit_agrees {factor : context ⊢ (.real .positive)}
    (factorEvidence : ValueEvidence environment (FirstOrder.real .positive) factor) {input : Ty}
    (inputType : FirstOrder input) (parameter : α) (value : input.denote base) :
    ENNReal.finite ((positiveExhibit factorEvidence inputType).eval (value, encode parameter)) =
      scaleJacobian ((Phrase.widen (e := .all) rfl factor).eval base factorEvidence.pure
        (encode parameter)).val := by
  simp only [positiveExhibit, Exact.Plan.ChurchValue.eval, phrase_eval]
  show ENNReal.finite ((UnaryOp.eval base (.widen (e := .nonneg) rfl)
      ((factor.weaken input).eval base (weakenValue factorEvidence inputType).pure
        (value, encode parameter)))) = _
  rw [weaken_eval _ factorEvidence.pure, finite_positiveToNNReal]
  exact (scaleJacobian_of_positive (factor.eval base factorEvidence.pure _).property).symm

@[macro_inline] def jacobianScaleBy {factor : context ⊢ (.real .positive)}
    (factorEvidence : ValueEvidence environment (FirstOrder.real .positive) factor) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.mul rfl (.widen (e := .all) rfl (factor.weaken (.real .all))) (.var .head)) lebesgueAt
      lebesgueAt :=
  jacobianScaleWith (factor := (ch% toReal factor : context ⊢ ℝ))
    ⟨factorEvidence.pure, ValueMeasurable.unary (.widen (e := .all) rfl) factorEvidence.measurable⟩
    (positiveExhibit factorEvidence (FirstOrder.real .all))
    (positiveExhibit_agrees factorEvidence (FirstOrder.real .all)) fun _ => by
      simp only [phrase_eval]
      exact nonzero_of_positive (factor.eval base factorEvidence.pure _).property

@[macro_inline] def jacobianNeg :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.neg (.var .head)) lebesgueAt lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.unary .neg (ValueMeasurable.var _ .head)⟩ (oneValue _)
    fun _ function measurable => by
      simp only [Exact.Plan.ChurchValue.eval, oneValue, phrase_eval, Var.get]
      show lintegral Carrier.Stock.Real.real.measure (fun value =>
          ENNReal.mul (ENNReal.finite (NNReal.ofRat 1
              (by decide))) (function (UnaryOp.eval base .neg value))) = _
      rw [literal_one]
      exact (lintegral_congr _ fun _ => ENNReal.one_mul _).trans
        (lintegral_realStock_neg measurable)

variable {input : Ty} {inputType : FirstOrder input} {map : (context, input) ⊢ (.real .all)}
  {reference : α → Measure inputType.space}

@[macro_inline] def jacobianScaleWithOf {factor : context ⊢ (.real .all)}
    (factorEvidence : ValueEvidence environment (FirstOrder.real .all) factor)
    (exhibit : Exact.Plan.ChurchValue (FirstOrderContext.cons inputType environment)
      (.real .nonneg))
    (agrees : ∀ parameter value,
      ENNReal.finite (exhibit.eval (value, encode parameter)) =
        scaleJacobian (factor.eval base factorEvidence.pure (encode parameter)).val)
    (nonzero : ∀ parameter, (factor.eval base factorEvidence.pure (encode parameter)).val ≠ zero)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.mul rfl (factor.weaken input) map) reference lebesgueAt :=
  .ofChange
    ⟨_,
      ValueMeasurable.binary (.mul rfl) (weakenValue factorEvidence inputType).measurable
        inner.valueMeasurable⟩
    (exhibit.mul inner.exhibit) fun parameter function measurable => by
      have scaled : ENNRealMeasurable (FirstOrder.real .all).space (fun value =>
        ENNReal.mul (scaleJacobian (factor.eval base factorEvidence.pure (encode parameter)).val)
          (function (BinaryOp.eval base (.mul rfl)
            (factor.eval base factorEvidence.pure (encode parameter)) value))) :=
        ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
          (measurable.comp (lineScale_measurable _))
      refine Eq.trans ?_
        ((inner.change inner.pure parameter _ scaled).trans
          (lintegral_realStock_scale _ (nonzero parameter) measurable))
      refine lintegral_congr _ fun value => ?_
      simp only [phrase_eval]
      show ENNReal.mul _
          (function (BinaryOp.eval base (.mul rfl)
            ((factor.weaken input).eval base (weakenValue factorEvidence inputType).pure
              (value, encode parameter))
            _)) = _
      rw [Exact.Plan.ChurchValue.mul_eval_finite, agrees, weaken_eval _ factorEvidence.pure,
        ENNReal.mul_comm (scaleJacobian _), ENNReal.mul_assoc]

@[macro_inline] def jacobianScaleOf (factor : Rat) (positive : 0 < factor)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.mul rfl (.rat .all ⟨factor, rfl⟩) map) reference lebesgueAt :=
  jacobianScaleWithOf (factor := (ch% factor : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨factor, rfl⟩⟩
    ⟨ch% (⟨factor, decide_eq_true (Rat.le_of_lt positive)⟩ : RatIn .nonneg),
      ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) _⟩⟩
    (fun _ _ => by
      simp only [Exact.Plan.ChurchValue.eval, phrase_eval]; exact literal_scaleJacobian positive)
    (fun _ => by simp only [phrase_eval]; exact ofRat_ne_zero_of_positive positive) inner

@[macro_inline] def jacobianScaleNegativeOf (factor : Rat) (negative : factor < 0)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.mul rfl (.rat .all ⟨factor, rfl⟩) map) reference lebesgueAt :=
  jacobianScaleWithOf (factor := (ch% factor : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨factor, rfl⟩⟩
    ⟨ch% (⟨-factor, decide_eq_true (Rat.le_of_lt (neg_positive negative))⟩ : RatIn .nonneg),
      ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) _⟩⟩
    (fun _ _ => by
      simp only [Exact.Plan.ChurchValue.eval, phrase_eval]
      exact literal_scaleJacobian_negative negative)
    (fun _ => by simp only [phrase_eval]; exact ofRat_ne_zero_of_negative negative) inner

@[macro_inline] def jacobianScaleByOf {factor : context ⊢ (.real .positive)}
    (factorEvidence : ValueEvidence environment (FirstOrder.real .positive) factor)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.mul rfl (.widen (e := .all) rfl (factor.weaken input)) map) reference lebesgueAt :=
  jacobianScaleWithOf (factor := (ch% toReal factor : context ⊢ ℝ))
    ⟨factorEvidence.pure, ValueMeasurable.unary (.widen (e := .all) rfl) factorEvidence.measurable⟩
    (positiveExhibit factorEvidence inputType) (positiveExhibit_agrees factorEvidence inputType)
    (fun _ => by
      simp only [phrase_eval]
      exact nonzero_of_positive (factor.eval base factorEvidence.pure _).property) inner

@[macro_inline] def jacobianShiftByOf {shift : context ⊢ (.real .all)}
    (shiftEvidence : ValueEvidence environment (FirstOrder.real .all) shift)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.add rfl map (shift.weaken input)) reference lebesgueAt :=
  .ofChange
    ⟨_,
      ValueMeasurable.binary (.add rfl) inner.valueMeasurable
        (weakenValue shiftEvidence inputType).measurable⟩
    inner.exhibit fun parameter function measurable => by
      refine Eq.trans (lintegral_congr _ fun value => ?_)
        ((inner.change inner.pure parameter
            (fun value =>
              function (BinaryOp.eval base (.add rfl) value
                (shift.eval base shiftEvidence.pure (encode parameter))))
            (measurable.comp (lineAddRight_measurable _))).trans
          (lintegral_realStock_translate_right _ measurable))
      simp only [phrase_eval]
      show ENNReal.mul _
          (function (BinaryOp.eval base (.add rfl) _
            ((shift.weaken input).eval base (weakenValue shiftEvidence inputType).pure
              (value, encode parameter)))) = _
      rw [weaken_eval _ shiftEvidence.pure]

@[macro_inline] def jacobianShiftByLeftOf {shift : context ⊢ (.real .all)}
    (shiftEvidence : ValueEvidence environment (FirstOrder.real .all) shift)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.add rfl (shift.weaken input) map) reference lebesgueAt :=
  .ofChange
    ⟨_,
      ValueMeasurable.binary (.add rfl) (weakenValue shiftEvidence inputType).measurable
        inner.valueMeasurable⟩
    inner.exhibit fun parameter function measurable => by
      refine Eq.trans (lintegral_congr _ fun value => ?_)
        ((inner.change inner.pure parameter
            (fun value =>
              function (BinaryOp.eval base (.add rfl)
                (shift.eval base shiftEvidence.pure (encode parameter)) value))
            (measurable.comp (lineAddLeft_measurable _))).trans
          (lintegral_realStock_translate _ measurable))
      simp only [phrase_eval]
      show ENNReal.mul _
          (function (BinaryOp.eval base (.add rfl)
            ((shift.weaken input).eval base (weakenValue shiftEvidence inputType).pure
              (value, encode parameter))
            _)) = _
      rw [weaken_eval _ shiftEvidence.pure]

@[macro_inline] def jacobianTranslateOf (shift : Rat)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.add rfl map (.rat .all ⟨shift, rfl⟩)) reference lebesgueAt :=
  jacobianShiftByOf (shift := (ch% shift : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨shift, rfl⟩⟩ inner

@[macro_inline] def jacobianTranslateLeftOf (shift : Rat)
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all)
      (.add rfl (.rat .all ⟨shift, rfl⟩) map) reference lebesgueAt :=
  jacobianShiftByLeftOf (shift := (ch% shift : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨shift, rfl⟩⟩ inner

@[macro_inline] def jacobianNegOf
    (inner : JacobianAnswer environment encode inputType (FirstOrder.real .all) map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType (FirstOrder.real .all) (.neg map) reference
      lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.unary .neg inner.valueMeasurable⟩ inner.exhibit
    fun parameter function measurable => by
      simp only [phrase_eval]
      exact (inner.change inner.pure parameter
          (fun value => function (UnaryOp.eval base .neg value))
          (measurable.comp (unary_eval_measurable .neg (.real .all) (.real .all)))).trans
        (lintegral_realStock_neg measurable)

@[macro_inline] def jacobianShiftBy {shift : context ⊢ (.real .all)}
    (shiftEvidence : ValueEvidence environment (FirstOrder.real .all) shift) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.add rfl (.var .head) (shift.weaken (.real .all))) lebesgueAt lebesgueAt :=
  jacobianShiftByOf shiftEvidence (jacobianIdentity lebesgueAt)

@[macro_inline] def jacobianShiftByLeft {shift : context ⊢ (.real .all)}
    (shiftEvidence : ValueEvidence environment (FirstOrder.real .all) shift) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.add rfl (shift.weaken (.real .all)) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianShiftByLeftOf shiftEvidence (jacobianIdentity lebesgueAt)

@[macro_inline] def jacobianTranslate (shift : Rat) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.add rfl (.var .head) (.rat .all ⟨shift, rfl⟩)) lebesgueAt lebesgueAt :=
  jacobianShiftBy (shift := (ch% shift : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨shift, rfl⟩⟩

@[macro_inline] def jacobianTranslateLeft (shift : Rat) :
    JacobianAnswer environment encode (FirstOrder.real .all) (FirstOrder.real .all)
      (.add rfl (.rat .all ⟨shift, rfl⟩) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianShiftByLeft (shift := (ch% shift : context ⊢ ℝ))
    ⟨rfl, ValueMeasurable.literal _ (.real .all) ⟨shift, rfl⟩⟩

noncomputable def jacobianMapCongr {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {input output : Ty} {inputType : FirstOrder input} {outputType : FirstOrder output}
    {map₁ map₂ : Val (input :: context) output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (inner : JacobianAnswer environment encode inputType outputType map₁ reference reference')
    (pure₂ : Pure map₂)
    (agree : ∀ ev₁ : ValueEvidence (FirstOrderContext.cons inputType environment) outputType map₁,
      ∀ env, map₂.eval base pure₂ env = map₁.eval base ev₁.pure env) :
    JacobianAnswer environment encode inputType outputType map₂ reference reference' where
  exhibit := inner.exhibit
  holds := by
    obtain ⟨target, witness, ⟨ev, denotes⟩, sat, real⟩ := inner.holds
    refine ⟨target, witness,
      ⟨⟨pure₂, Meaning.Measurable.Evidence.valueMeasurable _ outputType map₂ pure₂⟩,
        fun parameter value => ?_⟩,
      sat, real⟩
    exact (agree ev (value, encode parameter)).trans (denotes parameter value)

theorem shiftNegPure {context : Ctx} {shift : Val context (.real .all)}
    (pure : Pure shift) : Pure (.neg shift) := by
  simpa only [Core.Pure, Phrase.admitted] using pure

def shiftNegEvidence {context : Ctx} {environment : FirstOrderContext context}
    {shift : Val context (.real .all)}
    (shiftEvidence : ValueEvidence environment (.real .all) shift) :
    ValueEvidence environment (.real .all) (.neg shift) where
  pure := shiftNegPure shiftEvidence.pure
  measurable :=
    Meaning.Measurable.Evidence.valueMeasurable environment (.real .all) (.neg shift)
      (shiftNegPure shiftEvidence.pure)

noncomputable def jacobianSubByOf {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {input : Ty} {inputType : FirstOrder input}
    {map : Val (input :: context) (.real .all)}
    {reference : α → Measure inputType.space}
    {shift : Val context (.real .all)}
    (shiftEvidence : ValueEvidence environment (.real .all) shift)
    (inner : JacobianAnswer environment encode inputType (.real .all) map reference lebesgueAt) :
    JacobianAnswer environment encode inputType (.real .all)
      (Val.sub map (shift.weaken input)) reference lebesgueAt :=
  let translated := jacobianShiftByOf (shiftNegEvidence shiftEvidence) inner
  jacobianMapCongr translated
    (by
      have mapPure := translated.holds.choose_spec.choose_spec.1.choose.pure
      simp only [Core.Pure, Phrase.admitted, Bool.and_eq_true] at mapPure ⊢
      exact ⟨mapPure.1, (Phrase.admitted_rename shift _).trans shiftEvidence.pure⟩)
    (fun ev₁ env => by
      simp only [phrase_eval, BinaryOp.eval]
      unfold Phrase.weaken
      rw [congrFun (Phrase.eval_rename base shift _ _) env,
        congrFun (Phrase.eval_rename base shift.neg _ _) env]
      simp only [phrase_eval, UnaryOp.eval]
      dsimp only [Ty.denote]
      apply Subtype.ext
      exact Probability.Real.Construction.Dedekind.sub_eq_add_neg _ _)

noncomputable def jacobianSubBy {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {shift : Val context (.real .all)}
    (shiftEvidence : ValueEvidence environment (.real .all) shift) :
    JacobianAnswer environment encode (.real .all) (.real .all)
      (Val.sub (.var .head) (shift.weaken (.real .all))) lebesgueAt lebesgueAt :=
  jacobianSubByOf shiftEvidence (jacobianIdentity lebesgueAt)

noncomputable def jacobianSubByLeftOf {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {input : Ty} {inputType : FirstOrder input}
    {map : Val (input :: context) (.real .all)}
    {reference : α → Measure inputType.space}
    {shift : Val context (.real .all)}
    (shiftEvidence : ValueEvidence environment (.real .all) shift)
    (inner : JacobianAnswer environment encode inputType (.real .all) map reference lebesgueAt) :
    JacobianAnswer environment encode inputType (.real .all)
      (Val.sub (shift.weaken input) map) reference lebesgueAt :=
  let translated := jacobianShiftByLeftOf shiftEvidence (jacobianNegOf inner)
  jacobianMapCongr translated
    (by
      have mapPure := translated.holds.choose_spec.choose_spec.1.choose.pure
      have subPure : Pure (Val.sub (shift.weaken input) map) := by
        simpa only [Core.Pure, Phrase.admitted] using mapPure
      exact subPure)
    (fun ev₁ env => by
      dsimp only [Ty.denote, base]
      apply Subtype.ext
      simp only [phrase_eval, UnaryOp.eval, BinaryOp.eval]
      exact Probability.Real.Construction.Dedekind.sub_eq_add_neg _ _)

noncomputable def jacobianSubByLeft {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {shift : Val context (.real .all)}
    (shiftEvidence : ValueEvidence environment (.real .all) shift) :
    JacobianAnswer environment encode (.real .all) (.real .all)
      (Val.sub (shift.weaken (.real .all)) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianSubByLeftOf shiftEvidence (jacobianIdentity lebesgueAt)

noncomputable def jacobianSubRightOf {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {input : Ty} {inputType : FirstOrder input}
    {map : Val (input :: context) (.real .all)}
    {reference : α → Measure inputType.space}
    (shift : Rat)
    (inner : JacobianAnswer environment encode inputType (.real .all) map reference lebesgueAt) :
    JacobianAnswer environment encode inputType (.real .all)
      (Val.sub map (.rat .all ⟨shift, rfl⟩)) reference lebesgueAt :=
  let translated := jacobianTranslateOf (-shift) inner
  jacobianMapCongr translated
    (by
      have mapPure := translated.holds.choose_spec.choose_spec.1.choose.pure
      have subPure : Pure (Val.sub map (.rat .all ⟨shift, rfl⟩)) := by
        simpa only [Core.Pure, Phrase.admitted] using mapPure
      exact subPure)
    (fun ev₁ env => by
      dsimp only [Ty.denote, base]
      apply Subtype.ext
      simp only [phrase_eval, BinaryOp.eval, LiteralForm.denote]
      rw [Probability.Real.Construction.Dedekind.sub_eq_add_neg,
        Probability.Real.Construction.Dedekind.ofRat_neg])

noncomputable def jacobianSubRight {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    (shift : Rat) :
    JacobianAnswer environment encode (.real .all) (.real .all)
      (Val.sub (.var .head) (.rat .all ⟨shift, rfl⟩)) lebesgueAt lebesgueAt :=
  jacobianSubRightOf shift (jacobianIdentity lebesgueAt)

noncomputable def jacobianSubLeftOf {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    {input : Ty} {inputType : FirstOrder input}
    {map : Val (input :: context) (.real .all)}
    {reference : α → Measure inputType.space}
    (shift : Rat)
    (inner : JacobianAnswer environment encode inputType (.real .all) map reference lebesgueAt) :
    JacobianAnswer environment encode inputType (.real .all)
      (Val.sub (.rat .all ⟨shift, rfl⟩) map) reference lebesgueAt :=
  let translated := jacobianTranslateLeftOf shift (jacobianNegOf inner)
  jacobianMapCongr translated
    (by
      have mapPure := translated.holds.choose_spec.choose_spec.1.choose.pure
      have subPure : Pure (Val.sub (.rat .all ⟨shift, rfl⟩) map) := by
        simpa only [Core.Pure, Phrase.admitted] using mapPure
      exact subPure)
    (fun ev₁ env => by
      dsimp only [Ty.denote, base]
      apply Subtype.ext
      simp only [phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote]
      exact Probability.Real.Construction.Dedekind.sub_eq_add_neg _ _)

noncomputable def jacobianSubLeft {α : Type} {context : Ctx}
    {environment : FirstOrderContext context} {encode : α → Env base context}
    (shift : Rat) :
    JacobianAnswer environment encode (.real .all) (.real .all)
      (Val.sub (.rat .all ⟨shift, rfl⟩) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianSubLeftOf shift (jacobianIdentity lebesgueAt)

end Line

section Pair

variable {current auxiliary next reverse : Ty} (currentType : FirstOrder current)
  (auxiliaryType : FirstOrder auxiliary) (nextType : FirstOrder next)
  (reverseType : FirstOrder reverse)

def churchPairMapSubject :
    Core.Answer.Subject (α →
      current.denote base →
      auxiliary.denote base →
      next.denote base × reverse.denote base) where
  Source := (context, current, auxiliary) ⊢ next × reverse
  denotes map function :=
    ∃ evidence : ValueEvidence
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (.product nextType reverseType) map,
      ∀ parameter value auxiliaryValue,
        map.eval base evidence.pure (auxiliaryValue, value, encode parameter) =
          function parameter value auxiliaryValue
  functional := fun ⟨_, left⟩ ⟨_, right⟩ =>
    funext fun parameter =>
      funext fun value =>
        funext fun auxiliaryValue =>
          (left parameter value auxiliaryValue).symm.trans (right parameter value auxiliaryValue)

def churchPairDensityFamily :
    Core.Request.Interface (α → current.denote base → auxiliary.denote base → ENNReal) where
  Exhibit := Exact.Plan.ChurchValue
    (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
    (.real .nonneg)
  realizes delivered jacobian :=
    ∀ parameter value auxiliaryValue,
      ENNReal.finite (delivered.eval (auxiliaryValue, value, encode parameter)) =
        jacobian parameter value auxiliaryValue

def pairJacobianRequest {X U Y V : Type} {spaceX : Space X} {spaceU : Space U} {spaceY : Space Y}
    {spaceV : Space V} (delivery : Core.Request.Interface (α → X → U → ENNReal))
    (reference : α → Measure spaceX) (forward : α → Measure spaceU)
    (reference' : α → Measure spaceY) (backward : α → Measure spaceV) :
    Core.Request (α → X → U → Y × V) :=
  Core.Request.request delivery fun map jacobian =>
    ∀ parameter (function : Y × V → ENNReal),
      ENNRealMeasurable (Space.product spaceY spaceV) function →
        lintegral (reference parameter) (fun value =>
            lintegral (forward parameter) (fun auxiliaryValue =>
              ENNReal.mul (jacobian parameter value auxiliaryValue)
                (function (map parameter value auxiliaryValue)))) =
          lintegral (reference' parameter) (fun nextValue =>
            lintegral (backward parameter) (fun reverseValue => function (nextValue, reverseValue)))

abbrev PairJacobianAnswer (map : (context, current, auxiliary) ⊢ next × reverse)
    (reference : α → Measure currentType.space) (forward : α → Measure auxiliaryType.space)
    (reference' : α → Measure nextType.space) (backward : α → Measure reverseType.space) :=
  Core.Answer
    (churchPairMapSubject environment encode currentType auxiliaryType nextType reverseType)
    (pairJacobianRequest (churchPairDensityFamily environment encode currentType auxiliaryType)
      reference forward reference' backward)
    map

variable {environment encode currentType auxiliaryType nextType reverseType}
  {reference : α → Measure currentType.space} {forward : α → Measure auxiliaryType.space}
  {reference' : α → Measure nextType.space} {backward : α → Measure reverseType.space}

@[macro_inline] def PairJacobianAnswer.ofChange
    {map : (context, current, auxiliary) ⊢ next × reverse}
    (evidence : ValueEvidence
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType) map)
    (exhibit : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (change : ∀ parameter (function : next.denote base × reverse.denote base → ENNReal),
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
        lintegral (reference parameter) (fun value =>
            lintegral (forward parameter) (fun auxiliaryValue =>
              ENNReal.mul (.finite (exhibit.eval (auxiliaryValue, value, encode parameter)))
                (function
                  (map.eval base evidence.pure (auxiliaryValue, value, encode parameter))))) =
          lintegral (reference' parameter) (fun nextValue =>
            lintegral (backward parameter)
              (fun reverseValue => function (nextValue, reverseValue)))) :
    PairJacobianAnswer environment encode currentType auxiliaryType nextType reverseType map
      reference forward reference' backward where
  exhibit := exhibit
  holds := ⟨_, _, ⟨evidence, fun _ _ _ => rfl⟩, change, fun _ _ _ => rfl⟩

theorem PairJacobianAnswer.change {map : (context, current, auxiliary) ⊢ next × reverse}
    (answer : PairJacobianAnswer environment encode currentType auxiliaryType nextType reverseType
      map reference forward reference' backward)
    (pure : Pure map) (parameter : α) (function : next.denote base × reverse.denote base → ENNReal)
    (measurable : ENNRealMeasurable (Space.product nextType.space reverseType.space) function) :
    lintegral (reference parameter) (fun value =>
        lintegral (forward parameter) (fun auxiliaryValue =>
          ENNReal.mul (.finite (answer.exhibit.eval (auxiliaryValue, value, encode parameter)))
            (function (map.eval base pure (auxiliaryValue, value, encode parameter))))) =
      lintegral (reference' parameter) (fun nextValue =>
        lintegral (backward parameter)
          (fun reverseValue => function (nextValue, reverseValue))) := by
  obtain ⟨target, witness, ⟨_, denotes⟩, satisfies, realizes⟩ := answer.holds
  have jacobian : witness =
      fun parameter value auxiliaryValue =>
        ENNReal.finite (answer.exhibit.eval (auxiliaryValue, value, encode parameter)) :=
    funext fun parameter =>
      funext fun value =>
        funext fun auxiliaryValue => (realizes parameter value auxiliaryValue).symm
  have mapped : target =
      fun parameter value auxiliaryValue =>
        map.eval base pure (auxiliaryValue, value, encode parameter) := funext fun parameter =>
    funext fun value => funext fun auxiliaryValue => (denotes parameter value auxiliaryValue).symm
  subst jacobian mapped
  exact satisfies parameter function measurable

theorem lintegral_second_measurable {X V : Type} {spaceX : Space X} {spaceV : Space V}
    (measure : Measure spaceV) (finite : Measure.SFinite measure) {function : X × V → ENNReal}
    (measurable : ENNRealMeasurable (Space.product spaceX spaceV) function) :
    ENNRealMeasurable spaceX
      (fun value => lintegral measure (fun second => function (value, second))) := by
  have joint := Kernel.lintegral_measurable_joint (Kernel.const spaceX measure)
    (Kernel.IsSFinite.const spaceX finite)
    (function := fun value second => function (value, second)) measurable
  simpa only [Kernel.const_apply] using joint

@[macro_inline] def pairKeep {map : (context, current) ⊢ next}
    (law : α → Measure auxiliaryType.space)
    (lawFinite : ∀ parameter, Measure.SFinite (law parameter))
    (inner : JacobianAnswer environment encode currentType nextType map reference reference') :
    PairJacobianAnswer environment encode currentType auxiliaryType nextType auxiliaryType
      (.pair (map.weaken auxiliary) (.var .head)) reference law reference' law :=
  .ofChange
    ⟨_,
      ValueMeasurable.pair
        (ValueMeasurable.rename inner.valueMeasurable _ (Renaming.weaken auxiliary))
        (ValueMeasurable.var _ .head)⟩
    (inner.exhibit.weaken auxiliaryType) fun parameter function measurable => by
      refine Eq.trans ?_
        (inner.change inner.pure parameter _
          (lintegral_second_measurable (law parameter) (lawFinite parameter) measurable))
      refine lintegral_congr _ fun value => ?_
      refine Eq.trans ?_
        (lintegral_smul _ _
          (measurable.comp
            (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))))
      refine lintegral_congr _ fun auxiliaryValue => ?_
      rw [Exact.Plan.ChurchValue.weaken_eval]
      simp only [phrase_eval, Var.get]
      exact congrArg (fun point => ENNReal.mul _ (function (point, auxiliaryValue)))
        (weaken_eval _ inner.pure _ _)

@[macro_inline] def pairSwap (reference : α → Measure currentType.space)
    (referenceFinite : ∀ parameter, Measure.SFinite (reference parameter))
    (law : α → Measure auxiliaryType.space)
    (lawFinite : ∀ parameter, Measure.SFinite (law parameter)) :
    PairJacobianAnswer environment encode currentType auxiliaryType auxiliaryType currentType
      (.pair (.var .head) (.var (.tail .head))) reference law law reference :=
  .ofChange
    ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ .head) (ValueMeasurable.var _ (.tail .head))⟩
    (oneValue _) fun parameter function measurable => by
      simp only [Exact.Plan.ChurchValue.eval, oneValue, phrase_eval, Var.get]
      exact (lintegral_congr _ fun _ =>
          lintegral_congr _ fun _ =>
            (congrArg (ENNReal.mul · _) literal_one).trans (ENNReal.one_mul _)).trans
        (lintegral_lintegral_swap _ _ (referenceFinite parameter) (lawFinite parameter)
          (function := fun pair => function (pair.2, pair.1))
          (measurable.comp (Space.swap_measurable _ _)))

@[macro_inline] def pairDiagonal {first : (context, current) ⊢ next}
    {second : (context, auxiliary) ⊢ reverse}
    (backwardFinite : ∀ parameter, Measure.SFinite (backward parameter))
    (firstAnswer : JacobianAnswer environment encode currentType nextType first reference
      reference')
    (secondAnswer : JacobianAnswer environment encode auxiliaryType reverseType second forward
      backward) :
    PairJacobianAnswer environment encode currentType auxiliaryType nextType reverseType
      (.pair (first.weaken auxiliary) (second.rename (Renaming.lift (Renaming.weaken current))))
      reference forward reference' backward :=
  .ofChange
    ⟨_,
      ValueMeasurable.pair
        (ValueMeasurable.rename firstAnswer.valueMeasurable _ (Renaming.weaken auxiliary))
        (ValueMeasurable.rename secondAnswer.valueMeasurable _
          (Renaming.lift (Renaming.weaken current)))⟩
    ((firstAnswer.exhibit.weaken auxiliaryType).mul
      ⟨secondAnswer.exhibit.value.rename (Renaming.lift (Renaming.weaken current)),
        ⟨_, ValueMeasurable.rename secondAnswer.exhibit.evidence.measurable _ _⟩⟩)
    fun parameter function measurable => by
      refine Eq.trans ?_
        (firstAnswer.change firstAnswer.pure parameter _
          (lintegral_second_measurable (backward parameter) (backwardFinite parameter) measurable))
      refine lintegral_congr _ fun value => ?_
      have inner := secondAnswer.change secondAnswer.pure parameter
        (fun reverseValue =>
          function (first.eval base firstAnswer.pure (value, encode parameter), reverseValue))
        (measurable.comp
          (Space.pair_measurable (MeasurableMap.constant _ _ _) (MeasurableMap.identity _)))
      refine Eq.trans ?_ (congrArg (ENNReal.mul _) inner)
      have atParameter : MeasurableMap auxiliaryType.space
          (FirstOrderContext.cons auxiliaryType environment).space
          (fun auxiliaryValue => (auxiliaryValue, encode parameter)) :=
        Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)
      refine Eq.trans ?_
        (lintegral_smul _ _
          (ENNRealMeasurable.mul
            (ennreal_of_nnreal_measurable
              ((MeasurableMap.comp secondAnswer.exhibit.evidence.measurable atParameter)))
            (measurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ _)
              (MeasurableMap.comp secondAnswer.valueMeasurable atParameter)))))
      refine lintegral_congr _ fun auxiliaryValue => ?_
      rw [Exact.Plan.ChurchValue.mul_eval_finite, Exact.Plan.ChurchValue.weaken_eval,
        ENNReal.mul_assoc]
      simp only [Exact.Plan.ChurchValue.eval, Phrase.eval_rename, JDen.comap, Renaming.eval_lift,
        Renaming.eval_weaken, phrase_eval]
      exact congrArg (fun point => ENNReal.mul _ (ENNReal.mul _ (function point)))
        (Prod.ext (weaken_eval _ firstAnswer.pure _ _) rfl)

end Pair

end RePPL.Inference.Density.Densities.Jacobian

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
