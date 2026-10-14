import RePPL.Ag.Continuous.PseudoMarginal
import RePPL.Ag.Continuous.SMC
import Trust.Claim

/-! Encodings that carry their measurability.

A request about a parameterized program fixes a parameter space, the program's
environment, and a way to encode each parameter as an environment. `Encoding`
bundles that map with the measurability that makes the request's kernel a
kernel, so a template takes one argument where it took a map and a proof, and
unification assigns the encoding whole: it is data of structure type, never a
function-typed proof that unification eta-expands and then cannot assign.

Three instances serve search, and their keys are disjoint: `closed` at
`FirstOrderContext.space`, `extend` at `Space.product`, and `value` at
`FirstOrder.space`. Every other encoding, a model's or a family's, is a
semireducible `def` passed by name. Search runs only when a user's goal is
elaborated, through `infer_encoding`; `derive` never searches.

While templates move to class form, each `Encoded.` form is a reducible
abbreviation of today's pair form at the encoding's projections, so templates
of both forms serve goals of the class form at reducible transparency.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Lean Elab Tactic Meta
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics

/-- How a request's parameters become its program's environment, with the
measurability that makes the request's kernel a kernel. -/
structure Encoding {α : Type} (source : Space α) {context : Ctx}
    (environment : FirstOrderContext context) : Type where
  encode : α → Env base context
  measurable : MeasurableMap source environment.space encode

attribute [class] Encoding

namespace Encoding

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- A map with its proof, as an encoding. -/
@[reducible, trust_claim] def ofPair (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Encoding source environment :=
  ⟨encode, measurable⟩

/-- A kernel on the environment, read at the encoded parameters. It is
reducible, as `ofPair` is, so a reference spelled `encoding.read kernel` is the
`precomp` form that `derive` and the density rules match at reducible
transparency. -/
@[reducible, trust_claim] noncomputable def read {β : Type} {target : Space β}
    (encoding : Encoding source environment) (kernel : Kernel environment.space target) :
    Kernel source target :=
  kernel.precomp encoding.encode encoding.measurable

/-- The evidence of the empty environment. -/
@[trust_claim] theorem emptyContext : FirstOrderContext [] := True.intro

/-- The parameters are the environment. No parameters is `closed` at the empty
context. -/
@[trust_claim] instance closed (environment : FirstOrderContext context) :
    Encoding environment.space environment :=
  ⟨fun input => input, MeasurableMap.identity environment.space⟩

/-- One value deeper: the parameters paired with a value of the carrier. It is
reducible, so its projections reduce to today's `densityEncode` and
`stepInput_measurable` at reducible transparency, where `rw` and `derive`
match: a lemma stated over the extended pair rewrites a goal stated at
`extend`. -/
@[reducible, trust_claim] instance extend {ty : Ty} (carrier : FirstOrder ty)
    [inner : Encoding source environment] :
    Encoding (Space.product source carrier.space) (FirstOrderContext.cons carrier environment) :=
  ⟨densityEncode inner.encode, stepInput_measurable carrier inner.encode inner.measurable⟩

/-- One first-order parameter as a one-entry environment. The instance builds
its own environment, so search under `extend` finds it: an environment is a
proof, and unifying proofs assigns nothing. -/
@[trust_claim] instance value {ty : Ty} (carrier : FirstOrder ty) :
    Encoding carrier.space (FirstOrderContext.cons carrier emptyContext) :=
  ⟨fun point => (point, ()),
    Space.pair_measurable (MeasurableMap.identity carrier.space)
      (MeasurableMap.constant carrier.space (Space.discrete Unit) ())⟩

end Encoding

section Printing

open Lean PrettyPrinter Delaborator SubExpr

/-- Print `Encoding.encode` as `encoding.encode` whatever the encoding's term,
as a projection reads in the source, rather than as an application. -/
@[delab app.RePPL.Ag.Continuous.Encoding.encode]
def delabEncodingEncode : Delab := withOverApp 5 do
  let encoding ← withNaryArg 4 delab
  return ⟨mkNode ``Lean.Parser.Term.proj #[encoding, mkAtom ".", mkIdent `encode]⟩

/-- Print `Encoding.measurable` as `encoding.measurable`. -/
@[delab app.RePPL.Ag.Continuous.Encoding.measurable]
def delabEncodingMeasurable : Delab := withOverApp 5 do
  let encoding ← withNaryArg 4 delab
  return ⟨mkNode ``Lean.Parser.Term.proj #[encoding, mkAtom ".", mkIdent `measurable]⟩

end Printing

/-- Find the encoding a goal's parameter space and environment determine, or
refuse in one line. -/
syntax (name := inferEncoding) "infer_encoding" : tactic

@[tactic inferEncoding] def evalInferEncoding : Tactic := fun _ => do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeTypeAnnotations
  match ← synthInstance? type with
  | some found =>
    goal.assign found
    replaceMainGoal []
  | none =>
    let arguments := type.getAppArgs
    unless type.isAppOfArity ``Encoding 4 do
      throwError "infer_encoding: the goal{indentExpr type}\nis not an encoding"
    throwError "no encoding of `{arguments[1]!}` into `{arguments[3]!}` is declared; name one \
      with `(encoding := …)`"

section Measurability

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- A Church value read at the encoded parameters is measurable: the value's
evidence composed with the encoding's measurability. -/
@[trust_claim] theorem ChurchValue.encoded_measurable {encoding : Encoding source environment}
    (delivered : ChurchValue environment result) :
    MeasurableMap source result.space fun parameter => delivered.eval (encoding.encode parameter) :=
  MeasurableMap.comp delivered.evidence.measurable encoding.measurable

/-- A Church value read at a parameter and a point is measurable on their
product. -/
@[trust_claim] theorem ChurchValue.extended_measurable {point : Ty} {carrier : FirstOrder point}
    {encoding : Encoding source environment}
    (delivered : ChurchValue (FirstOrderContext.cons carrier environment) result) :
    MeasurableMap (Space.product source carrier.space) result.space
      fun pair => delivered.eval (pair.2, encoding.encode pair.1) :=
  MeasurableMap.comp delivered.evidence.measurable
    (Encoding.extend carrier (inner := encoding)).measurable

end Measurability

/-! ### Class forms

Each is the pair form at the encoding's projections. The encoding is the last
explicit argument; subjects and answer types find it by search when it is
omitted. -/

namespace Encoded

variable {α : Type} {context : Ctx} {ty : Ty}

/-- The class form of `churchFamily`. -/
abbrev churchFamily (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (encoding : Encoding source environment) :
    Interface (Kernel source result.space) :=
  Continuous.churchFamily source environment result grade encoding.encode encoding.measurable

/-- The class form of `churchDensityFamily`. -/
abbrev churchDensityFamily {source : Space α} (environment : FirstOrderContext context)
    (point : FirstOrder ty) (encoding : Encoding source environment) :
    Interface (α → ty.denote base → ENNReal) :=
  Continuous.churchDensityFamily environment point encoding.encode

/-- The class form of `churchScalarFamily`. -/
abbrev churchScalarFamily {source : Space α} (environment : FirstOrderContext context)
    (encoding : Encoding source environment) : Interface (α → ENNReal) :=
  Continuous.churchScalarFamily environment encoding.encode

/-- The class form of `churchRealScalarFamily`. -/
abbrev churchRealScalarFamily {source : Space α} (environment : FirstOrderContext context)
    (encoding : Encoding source environment) : Interface (α → Carrier) :=
  Continuous.churchRealScalarFamily environment encoding.encode

/-- The class form of `churchCodeFamily`. -/
abbrev churchCodeFamily {source : Space α} (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encoding : Encoding source environment) :
    Interface (α → ty.denote base) :=
  Continuous.churchCodeFamily environment result encoding.encode

/-- The class form of `churchDensityCode`. -/
abbrev churchDensityCode {source : Space α} (environment : FirstOrderContext context)
    (point : FirstOrder ty) (encoding : Encoding source environment) :
    Interface (α → ty.denote base → ENNReal) :=
  Continuous.churchDensityCode environment point encoding.encode

/-- The class form of `churchEstimatorFamily`. -/
noncomputable abbrev churchEstimatorFamily {tableTy : Ty} (source : Space α)
    (environment : FirstOrderContext context) (table : FirstOrder tableTy)
    (encoding : Encoding source environment) : Interface (Estimator source table.space) :=
  Continuous.churchEstimatorFamily source environment table encoding.encode encoding.measurable

/-- The class form of `churchEstimatorSequence`. -/
noncomputable abbrev churchEstimatorSequence {tableTy : Nat → Ty} (source : Space α)
    (environment : FirstOrderContext context) (table : (count : Nat) → FirstOrder (tableTy count))
    (encoding : Encoding source environment) :
    Interface (EstimatorSequence source fun count => (table count).space) :=
  Continuous.churchEstimatorSequence source environment table encoding.encode encoding.measurable

/-- The class form of `churchChainFamily`. -/
abbrev churchChainFamily (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encoding : Encoding source environment) :
    Interface (TypedChain source result.space) :=
  Continuous.churchChainFamily source environment result encoding.encode encoding.measurable

/-- The class form of `churchWeightedUpToConstantRequest`. -/
noncomputable abbrev churchWeightedUpToConstantRequest (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encoding : Encoding source environment) : Request (Kernel source result.space) :=
  Continuous.churchWeightedUpToConstantRequest source environment result encoding.encode encoding.measurable

/-- The class form of `churchChainRequest`. -/
noncomputable abbrev churchChainRequest (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encoding : Encoding source environment) : Request (Kernel source result.space) :=
  Continuous.churchChainRequest source environment result encoding.encode encoding.measurable

/-- The class form of `ChurchSampleAnswer`. -/
abbrev ChurchSampleAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : context ⊢ Prob ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchSampleAnswer source environment result encoding.encode encoding.measurable
    program

/-- The class form of `ChurchDensityAnswer`. -/
abbrev ChurchDensityAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchDensityAnswer source environment result encoding.encode encoding.measurable
    grade program reference

/-- The class form of `ChurchIntegralAnswer`. -/
abbrev ChurchIntegralAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (integrand : ty.denote base → ENNReal)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchIntegralAnswer source environment result encoding.encode encoding.measurable
    grade program integrand

/-- The class form of `Mass p`: the integral of 1 under the program's measure. -/
abbrev ChurchMassAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  ChurchIntegralAnswer source environment result grade program (fun _ => ENNReal.one) encoding

/-- The class form of `ChurchRealIntegralAnswer`. -/
abbrev ChurchRealIntegralAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (integrand : α → ty.denote base → Carrier)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchRealIntegralAnswer source environment result encoding.encode
    encoding.measurable grade program integrand

/-- The class form of `ChurchDensityCodeAnswer`. -/
abbrev ChurchDensityCodeAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchDensityCodeAnswer source environment result encoding.encode
    encoding.measurable grade program reference

/-- The class form of `ChurchUnbiasedAnswer`. -/
abbrev ChurchUnbiasedAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {grade : Grade} (program : Code context grade ty) (count : Nat)
    (integrand : (context, ty) ⊢ ℝ)
    (encoding : Encoding source environment := by infer_encoding)
    (integrandPure : Pure integrand := by rfl) :=
  Continuous.ChurchUnbiasedAnswer source environment result encoding.encode encoding.measurable
    program count integrand integrandPure

/-- The class form of `ChurchConsistentAnswer`. -/
abbrev ChurchConsistentAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {grade : Grade} (program : Code context grade ty)
    {tableTy : Nat → Ty} (table : (count : Nat) → FirstOrder (tableTy count))
    (integrand : (context, ty) ⊢ ℝ)
    (encoding : Encoding source environment := by infer_encoding)
    (integrandPure : Pure integrand := by rfl) :=
  Continuous.ChurchConsistentAnswer source environment result encoding.encode
    encoding.measurable program table integrand integrandPure

/-- The class form of `ChurchAttemptAnswer`. -/
abbrev ChurchAttemptAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : context ⊢ Prob ty) (bound : α → ENNReal)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchAttemptAnswer source environment result encoding.encode encoding.measurable
    program bound

/-- The class form of `ChurchWeightedUpToConstantAnswer`. -/
abbrev ChurchWeightedUpToConstantAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (scored : context ⊢ Measure ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchWeightedUpToConstantAnswer source environment result encoding.encode encoding.measurable
    scored

/-- The class form of `ChurchChainAnswer`. -/
abbrev ChurchChainAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {grade : Grade} (program : Code context grade ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchChainAnswer source environment result encoding.encode encoding.measurable
    program

/-- The class form of `ChurchPopulationUpToConstantAnswer`. -/
abbrev ChurchPopulationUpToConstantAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (count : Nat) [NeZero count] (scored : context ⊢ Measure ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Continuous.ChurchPopulationUpToConstantAnswer source environment result encoding.encode encoding.measurable
    count scored

/-- The class form of `ChurchPopulationUnbiasedAnswer`. -/
abbrev ChurchPopulationUnbiasedAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (count : Nat) [NeZero count] (scored : context ⊢ Measure ty)
    (integrand : (context, ty) ⊢ ℝ)
    (encoding : Encoding source environment := by infer_encoding)
    (integrandPure : Pure integrand := by rfl) :=
  Continuous.ChurchPopulationUnbiasedAnswer source environment result encoding.encode
    encoding.measurable count scored integrand integrandPure

end Encoded

end RePPL.Ag.Continuous
