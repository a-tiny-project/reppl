module
public import RePPL.Inference.Exact.Stock
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Plan
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Deterministic

open RePPL.Inference.Exact.Requests

open Probability.Measure Probability.Measure.Real Probability.Real
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {context : Ctx} {ty : Ty}

/-- Binding code whose law at an input is a Dirac passes the Dirac's point to
the continuation, with the input kept beneath it. -/
@[trust_claim] theorem dirac_bind_apply {first : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    (interpretation : FirstOrderInterpretation environment firstType source)
    {body : Code (first :: context) right ty}
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      body)
    {input : Env base context} {value : first.denote base}
    (law : interpretation.kernel input = Measure.dirac firstType.space value) :
    (interpretation.bind continuation).kernel input = continuation.kernel (value, input) :=
  FirstOrderInterpretation.kernel_bind_point firstType _ interpretation continuation law

/-- Delivery as deterministic Church code over the encoded parameters: some
interpretation's law at every parameter is the Dirac at the delivered value. -/
@[implicit_reducible, trust_claim] def churchCodeFamily (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context) :
    Core.Request.Interface (α → ty.denote base) where
  Exhibit := context ⊢ Prob ty
  realizes code value :=
    ∃ interpretation : FirstOrderInterpretation environment result code,
      ∀ parameter,
        (interpretation).kernel (encode parameter) = Measure.dirac result.space (value parameter)

/-- A delivered value moved beneath one unused binder. -/
@[implicit_reducible, trust_claim] def _root_.RePPL.Inference.Exact.Plan.ChurchValue.weaken
    {environment : FirstOrderContext context} {result : FirstOrder ty} {bound : Ty}
    (delivered : Plan.ChurchValue environment result) (boundType : FirstOrder bound) :
    Plan.ChurchValue (FirstOrderContext.cons boundType environment) result where
  value := delivered.value.weaken bound
  evidence :=
    ⟨(delivered.value.admitted_rename _).trans delivered.evidence.pure,
      ValueMeasurable.rename delivered.evidence.measurable _ (Renaming.weaken bound)⟩

@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.weaken_eval
    {environment : FirstOrderContext context} {result : FirstOrder ty} {bound : Ty}
    (delivered : Plan.ChurchValue environment result) (boundType : FirstOrder bound)
    (value : bound.denote base) (input : Env base context) :
    (delivered.weaken boundType).eval (value, input) = delivered.eval input := by
  simp only [Plan.ChurchValue.eval, Plan.ChurchValue.weaken, Phrase.weaken, Phrase.eval_rename,
    JDen.comap, Renaming.eval_weaken]

/-- The same reading, at any purity evidence for the weakened value. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.weaken_value_eval
    {environment : FirstOrderContext context} {result : FirstOrder ty} {bound : Ty}
    (delivered : Plan.ChurchValue environment result) (boundType : FirstOrder bound)
    (pure : Pure (delivered.weaken boundType).value) (value : bound.denote base)
    (input : Env base context) :
    (delivered.weaken boundType).value.eval base pure (value, input) = delivered.eval input :=
  delivered.weaken_eval boundType value input

/-- The pointwise product of two delivered nonnegative values. -/
@[implicit_reducible, trust_claim] def _root_.RePPL.Inference.Exact.Plan.ChurchValue.mul
    {environment : FirstOrderContext context}
    (left right : Plan.ChurchValue environment (.real .nonneg)) :
    Plan.ChurchValue environment (.real .nonneg) where
  value := ch% left.value * right.value
  evidence :=
    ⟨_, ValueMeasurable.binary (.mul rfl) left.evidence.measurable right.evidence.measurable⟩

@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.mul_eval
    {environment : FirstOrderContext context}
    (left right : Plan.ChurchValue environment (.real .nonneg)) (input : Env base context) :
    (left.mul right).eval input = NNReal.mul (left.eval input) (right.eval input) := by
  simp only [Plan.ChurchValue.eval, Plan.ChurchValue.mul, phrase_eval]
  exact nonnegative_mul_eval _ _

/-- The product read in the extended reals, where a density lives. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.mul_eval_finite
    {environment : FirstOrderContext context}
    (left right : Plan.ChurchValue environment (.real .nonneg)) (input : Env base context) :
    ENNReal.finite ((left.mul right).eval input) =
      ENNReal.mul (ENNReal.finite (left.eval input)) (ENNReal.finite (right.eval input)) := by
  exact (congrArg ENNReal.finite (Plan.ChurchValue.mul_eval left right input)).trans
    (ENNReal.finite_mul_finite ((left.eval input)) ((right.eval input))).symm

/-- The code returning a delivered value. It is the embedding of values into
code delivery. -/
@[trust_claim] def _root_.RePPL.Inference.Exact.Plan.ChurchValue.toCode
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : Plan.ChurchValue environment result) : context ⊢ Prob ty :=
  ch% pure delivered.value

/-- The interpretation of a returned value. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.toCodeInterpretation
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : Plan.ChurchValue environment result) :
    FirstOrderInterpretation environment result delivered.toCode :=
  FirstOrderInterpretation.ret (value := delivered.value) delivered.evidence.pure

/-- A returned value's law is the Dirac at its meaning. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.toCode_apply
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : Plan.ChurchValue environment result) (input : Env base context) :
    (delivered.toCodeInterpretation).kernel input =
      Measure.dirac result.space (delivered.eval input) :=
  FirstOrderInterpretation.kernel_ret_eval delivered.evidence.pure _ input

/-- A value realizing a parameterized value realizes it as code. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Plan.ChurchValue.toCode_realizes
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} (delivered : Plan.ChurchValue environment result)
    {value : α → ty.denote base}
    (agreement : ∀ parameter, delivered.eval (encode parameter) = value parameter) :
    Core.Request.Realizes (churchCodeFamily environment result encode) delivered.toCode value :=
  ⟨delivered.toCodeInterpretation,
    fun parameter =>
      (delivered.toCode_apply (encode parameter)).trans
        (congrArg (Measure.dirac result.space) (agreement parameter))⟩

/-- The environment of a density's code: the point at the head, above the
encoded parameters. -/
@[trust_claim] def densityEncode (encode : α → Env base context) (pair : α × ty.denote base) :
    Env base (ty :: context) :=
  (pair.2, encode pair.1)

/-- Density delivery as deterministic Church code whose head variable is the
point. It is `churchCodeFamily` at nonnegative weights over the point and the
parameters, read into the extended reals. -/
@[implicit_reducible, trust_claim] def churchDensityCode (environment : FirstOrderContext context)
    (point : FirstOrder ty) (encode : α → Env base context) :
    Core.Request.Interface (α → ty.denote base → ENNReal) where
  Exhibit := (context, ty) ⊢ Prob ℝ≥0
  realizes code density :=
    ∃ weight : α × ty.denote base → NNReal,
      Core.Request.Realizes
          (churchCodeFamily (FirstOrderContext.cons point environment) (.real .nonneg)
            (densityEncode encode))
          code weight ∧
        ∀ parameter value, ENNReal.finite (weight (parameter, value)) = density parameter value

/-- A density realized by code with a stated Dirac law. The weight and the
density only state the law, so they never reach compiled code. -/
@[macro_inline, trust_claim] def densityCodeRealizer {environment : FirstOrderContext context}
    {point : FirstOrder ty} {encode : α → Env base context} {density : α → ty.denote base → ENNReal}
    (code : (context, ty) ⊢ Prob ℝ≥0) (weight : α × ty.denote base → NNReal)
    (realization : Core.Request.Realizes
      (churchCodeFamily (FirstOrderContext.cons point environment) (.real .nonneg)
        (densityEncode encode))
      code weight)
    (agreement : ∀ parameter value,
      ENNReal.finite (weight (parameter, value)) = density parameter value) :
    Core.Request.Realizer (churchDensityCode environment point encode) density :=
  ⟨code, weight, realization, agreement⟩

/-- A density delivered as a value is delivered as the code returning it. -/
@[macro_inline, trust_claim] def densityValueRealizer {environment : FirstOrderContext context}
    {point : FirstOrder ty} {encode : α → Env base context} {density : α → ty.denote base → ENNReal}
    (implementation : Core.Request.Realizer (Plan.churchDensityFamily environment point encode)
      density) : Core.Request.Realizer (churchDensityCode environment point encode) density :=
  densityCodeRealizer implementation.exhibit.toCode
    (fun pair => implementation.exhibit.eval (densityEncode encode pair))
    (implementation.exhibit.toCode_realizes fun _ => rfl)
    (fun parameter value => implementation.realization parameter value)

/-- A density against a stated reference, delivered as deterministic Church
code. -/
abbrev ChurchDensityCodeAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (grade : Grade)
    (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference) :=
  Core.Law.LawAnswer
    ((densityRequest (churchDensityCode environment result encode) reference).pullback
      (Plan.familyView source environment result encode measurable))
    program

end RePPL.Inference.Exact.Deterministic
