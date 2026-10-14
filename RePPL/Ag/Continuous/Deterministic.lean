import RePPL.Ag.Continuous.Plan
import RePPL.Ch.Semantics.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Deterministic Church code as delivery.

A pure value cannot call the library: exp, log, √ and π are `Code.realFn`, not
`Val`. A value that needs one is delivered as code whose law is a Dirac, and
the Dirac's point is the delivered value. `churchCodeFamily` states that for
any result type, and `churchDensityCode` is its instance at nonnegative weights
read into the extended reals. A pure value is such code through
`ChurchValue.toCode`, so every value realizer is also a code realizer.

A code exhibit runs natively once lowered. The finite evaluator refuses every
library call, so it never checks one.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Ch Ch.Semantics

variable {α : Type} {context : Ctx} {ty : Ty}

/-- Binding code whose law at an input is a Dirac passes the Dirac's point to
the continuation, with the input kept beneath it. -/
@[trust_claim] theorem dirac_bind_apply {first : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context left first}
    (interpretation : Interpretation environment firstType source)
    {body : Code (first :: context) right ty}
    (continuation : Interpretation (FirstOrderContext.cons firstType environment) result body)
    {input : Env base context} {value : first.denote base}
    (law : interpretation.meaning.kernel input = Measure.dirac firstType.space value) :
    (interpretation.bind continuation).meaning.kernel input =
      continuation.meaning.kernel (value, input) := by
  refine (Meaning.bind_apply interpretation.meaning continuation.meaning input).trans ?_
  rw [law]
  exact Measure.dirac_bind _ _

/-- Delivery as deterministic Church code over the encoded parameters: some
interpretation's law at every parameter is the Dirac at the delivered value. -/
@[implicit_reducible, trust_claim] def churchCodeFamily (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) : Interface (α → ty.denote base) where
  Exhibit := context ⊢ Prob ty
  realizes code value := ∃ interpretation : Interpretation environment result code,
    ∀ parameter,
      ⟦interpretation⟧ (encode parameter) = Measure.dirac result.space (value parameter)

/-- A delivered value moved beneath one unused binder. -/
@[implicit_reducible, trust_claim] def ChurchValue.weaken {environment : FirstOrderContext context} {result : FirstOrder ty}
    {bound : Ty} (delivered : ChurchValue environment result) (boundType : FirstOrder bound) :
    ChurchValue (FirstOrderContext.cons boundType environment) result where
  value := delivered.value.weaken bound
  evidence :=
    ⟨(delivered.value.admitted_rename _).trans delivered.evidence.pure,
      ValueMeasurable.rename delivered.evidence.measurable _ (Renaming.weaken bound)⟩

@[trust_claim] theorem ChurchValue.weaken_eval {environment : FirstOrderContext context}
    {result : FirstOrder ty} {bound : Ty} (delivered : ChurchValue environment result)
    (boundType : FirstOrder bound) (value : bound.denote base) (input : Env base context) :
    (delivered.weaken boundType).eval (value, input) = delivered.eval input := by
  simp only [ChurchValue.eval, ChurchValue.weaken, Phrase.weaken, Phrase.eval_rename, JDen.comap,
    Renaming.eval_weaken]

/-- The same reading, at any purity evidence for the weakened value. -/
@[trust_claim] theorem ChurchValue.weaken_value_eval {environment : FirstOrderContext context}
    {result : FirstOrder ty} {bound : Ty} (delivered : ChurchValue environment result)
    (boundType : FirstOrder bound) (pure : Pure (delivered.weaken boundType).value)
    (value : bound.denote base) (input : Env base context) :
    (delivered.weaken boundType).value.eval base pure (value, input) = delivered.eval input :=
  delivered.weaken_eval boundType value input

/-- The pointwise product of two delivered nonnegative values. -/
@[implicit_reducible, trust_claim] def ChurchValue.mul {environment : FirstOrderContext context}
    (left right : ChurchValue environment .nnreal) : ChurchValue environment .nnreal where
  value := .nnrealMul left.value right.value
  evidence := ⟨_, ValueMeasurable.nnrealMul left.evidence.measurable right.evidence.measurable⟩

@[trust_claim] theorem ChurchValue.mul_eval {environment : FirstOrderContext context}
    (left right : ChurchValue environment .nnreal) (input : Env base context) :
    (left.mul right).eval input = NNReal.mul (left.eval input) (right.eval input) :=
  rfl

/-- The product read in the extended reals, where a density lives. -/
@[trust_claim] theorem ChurchValue.mul_eval_finite {environment : FirstOrderContext context}
    (left right : ChurchValue environment .nnreal) (input : Env base context) :
    ENNReal.finite ((left.mul right).eval input) =
      ENNReal.mul (ENNReal.finite (left.eval input)) (ENNReal.finite (right.eval input)) := by
  rw [ChurchValue.mul_eval, ENNReal.finite_mul_finite]

/-- The code returning a delivered value. It is the embedding of values into
code delivery. -/
@[trust_claim] def ChurchValue.toCode {environment : FirstOrderContext context} {result : FirstOrder ty}
    (delivered : ChurchValue environment result) : context ⊢ Prob ty :=
  .ret delivered.value

/-- The interpretation of a returned value. -/
@[trust_claim] noncomputable def ChurchValue.toCodeInterpretation {environment : FirstOrderContext context}
    {result : FirstOrder ty} (delivered : ChurchValue environment result) :
    Interpretation environment result delivered.toCode :=
  Interpretation.ret delivered.value delivered.evidence.measurable

/-- A returned value's law is the Dirac at its meaning. -/
@[trust_claim] theorem ChurchValue.toCode_apply {environment : FirstOrderContext context}
    {result : FirstOrder ty} (delivered : ChurchValue environment result)
    (input : Env base context) :
    ⟦delivered.toCodeInterpretation⟧ input = Measure.dirac result.space (delivered.eval input) :=
  rfl

/-- A value realizing a parameterized value realizes it as code. -/
@[trust_claim] theorem ChurchValue.toCode_realizes {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    (delivered : ChurchValue environment result) {value : α → ty.denote base}
    (agreement : ∀ parameter, delivered.eval (encode parameter) = value parameter) :
    Realizes (churchCodeFamily environment result encode) delivered.toCode value :=
  ⟨delivered.toCodeInterpretation, fun parameter =>
    congrArg (Measure.dirac result.space) (agreement parameter)⟩

/-- The environment of a density's code: the point at the head, above the
encoded parameters. -/
@[trust_claim] def densityEncode (encode : α → Env base context) (pair : α × ty.denote base) :
    Env base (ty :: context) :=
  (pair.2, encode pair.1)

/-- Density delivery as deterministic Church code whose head variable is the
point. It is `churchCodeFamily` at nonnegative weights over the point and the
parameters, read into the extended reals. -/
@[implicit_reducible, trust_claim] def churchDensityCode (environment : FirstOrderContext context) (point : FirstOrder ty)
    (encode : α → Env base context) : Interface (α → ty.denote base → ENNReal) where
  Exhibit := (context, ty) ⊢ Prob ℝ≥0
  realizes code density := ∃ weight : α × ty.denote base → NNReal,
    Realizes (churchCodeFamily (FirstOrderContext.cons point environment) .nnreal
      (densityEncode encode)) code weight ∧
    ∀ parameter value, ENNReal.finite (weight (parameter, value)) = density parameter value

/-- A density realized by code with a stated Dirac law. The weight and the
density only state the law, so they never reach compiled code. -/
@[macro_inline, trust_claim] def densityCodeRealizer {environment : FirstOrderContext context}
    {point : FirstOrder ty}
    {encode : α → Env base context} {density : α → ty.denote base → ENNReal}
    (code : (context, ty) ⊢ Prob ℝ≥0) (weight : α × ty.denote base → NNReal)
    (realization : Realizes (churchCodeFamily (FirstOrderContext.cons point environment) .nnreal
      (densityEncode encode)) code weight)
    (agreement : ∀ parameter value,
      ENNReal.finite (weight (parameter, value)) = density parameter value) :
    Realizer (churchDensityCode environment point encode) density :=
  ⟨code, weight, realization, agreement⟩

/-- A density delivered as a value is delivered as the code returning it. -/
@[macro_inline, trust_claim] def densityValueRealizer {environment : FirstOrderContext context}
    {point : FirstOrder ty}
    {encode : α → Env base context} {density : α → ty.denote base → ENNReal}
    (implementation : Realizer (churchDensityFamily environment point encode) density) :
    Realizer (churchDensityCode environment point encode) density :=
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
  Answer (churchLawSubject context grade ty)
    ((densityRequest (churchDensityCode environment result encode) reference).pullback
      (familyView source environment result encode measurable)) program

end RePPL.Ag.Continuous
