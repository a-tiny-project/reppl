module

public import RePPL.Api
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Presentation
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Exact.Normalized.Kernel
meta import Trust.Claim
meta import RePPL.Inference.Core.Rules

@[expose] public section

/-!
# The normalized sampler request and its class forms

`NormalizedSampler p` asks for exact draws from `p`'s measure normalized by a
mass the sampler reads after `p`'s own parameters.

* `Encoded.NormalizedAnswer` is what `NormalizedSampler p` asks: the law
  request `Requests.Normalized.Law.normalizedAt` at the encoding's parameters,
  where its metadata is registered.
* `Encoded.ChurchNormalizedAnswer` is the same request read on first-order
  kernels (`normalizedRequest`), kept while proofs on kernels cross to the law.
* `Law.toLaw` and `Law.ofLaw` carry an answer between the two with the same
  code (`Law.toKernel` is `ofLaw` at a named carrier). First-order evidence is
  used there alone, to read the two laws as kernels.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.ExactBlock

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Exact.Requests Exact.Encoded Probability.Measure Probability.Real

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap parameters environment.space encode}
  {encoding : Encoding parameters environment}

/-- A sampler for a normalized target, open in a candidate normalizer. At a
point whose normalizer is the target's total mass, the sampler is the
normalized target wherever that exists. Elsewhere it is unconstrained. A
promoted `normalizeOk` is safe only at a finite nonzero mass at every input, so
a block whose mass vanishes at some context values has no normalized source to
ask a sampling request about.

A `Kernel` assigns a measure to each input. Here each input is a pair of
an original parameter and a candidate finite nonnegative mass. `delivery`
chooses how executable exhibits realize such kernels. Satisfaction requires
kernel equality with the target divided by its total mass only when the
candidate equals that mass and `IsNormalizable` supplies finite nonzero total
mass. The request itself imposes no equality at zero mass or an incorrect
candidate. -/
@[implicit_reducible] def normalizedRequest {β : Type} {output : Space β}
    (delivery : Core.Request.Interface
      (Kernel (Space.product parameters (FirstOrder.real .nonneg).space) output)) :
    Core.Request (Kernel (Space.product parameters (FirstOrder.real .nonneg).space) output) :=
  Core.Request.request delivery fun target sampler =>
    ∀ point : α × NNReal,
      target point Set.univ = ENNReal.finite point.2 →
        ∀ defined : Measure.IsNormalizable (target point),
          sampler point = Measure.normalize (target point) defined

/-- Surface request name for a conditional exact normalized sampler of an
unnormalized λCh `Measure` program: delivers normalized `Prob` code taking one
extra nonnegative-real input for a candidate total mass `z`, whose law equals
`program` rescaled by `1 / z` whenever `z` equals the program's finite nonzero
total mass.

Imposes no law guarantee when `z = 0`, when the target has infinite mass, or
when `z` disagrees with the true mass, so callers must pair the exhibit with a
certified `Mass` value (or discharge positive finite mass when composing).

Surface syntax: `request s : NormalizedSampler p := derive` (elaborating to
`Encoded.NormalizedAnswer`), with the extra normalizer parameter retained in
`#deliver s`. -/
@[api requests]
def NormalizedSampler : Core.RequestMetadata.State.Algorithms.Command.RequestName := {}

request_facts {
  key := ``normalizedRequest
  category := some .exactSampler }

/-- The class form of `NormalizedSampler p`: exact draws from the program's
measure normalized by a mass that the sampler reads after the program's own
parameters. -/
abbrev Encoded.ChurchNormalizedAnswer {ty : Ty} (parameters : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (grade : Grade)
    (program : Code context grade ty)
    (encoding : Encoding parameters environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((normalizedRequest (Encoded.churchFamily
        (Space.product parameters (FirstOrder.real .nonneg).space)
        (FirstOrderContext.cons (.real .nonneg) environment) result .prob
        (Encoding.extend (.real .nonneg) (inner := encoding)))).pullback
      (familyView (Space.product parameters (FirstOrder.real .nonneg).space)
        (FirstOrderContext.cons (.real .nonneg) environment) result
        (Encoding.extend (.real .nonneg) (inner := encoding)).encode
        (Encoding.extend (.real .nonneg) (inner := encoding)).measurable))
    (program.weaken (.real .nonneg))

/-- Encoded `Answer` type alias behind `NormalizedSampler program`: wraps
`Requests.Normalized.Law.normalizedAt` over `program.weaken (.real .nonneg)`,
delivering `Prob` code with one additional nonnegative-real parameter for the
candidate normalizer.

Discharges safe denotation of `program`, safe `Prob` denotation of the
delivered exhibit, and exact equality with the normalized target law whenever
the candidate equals `program`'s finite nonzero mass at an encoded parameter.
`environment` supplies first-order carriers for free variables, while the
result type `ty` stays general.

Surface users write `request s : NormalizedSampler program := derive` rather
than passing `parameters`, `environment`, and `encoding` explicitly. -/
@[api requests]
abbrev Encoded.NormalizedAnswer {ty : Ty} (parameters : Space α)
    (environment : FirstOrderContext context) {grade : Grade} (program : Code context grade ty)
    (encoding : Encoding parameters environment := by infer_encoding) :=
  Core.Law.LawAnswer
    (Exact.Normalized.Law.normalizedAt (Exact.Encoded.lawEncoding encoding.measurable) ty)
    (program.weaken (.real .nonneg))

end RePPL.Inference.Exact.Blocks.ExactBlock

namespace RePPL.Inference.Exact.Blocks.ExactBlock.Law

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Exact.Normalized.Law (normalizedAt)

variable {α : Type} {parameters : Measure.Space α} {context : Ctx}
  {environment : Ch.Carrier.Space.FirstOrderContext context} {ty : Ty}
  {result : Ch.Syntax.FirstOrder ty} {grade : Grade} {program : Code context grade ty}
  {encoding : Exact.Encoded.Encoding parameters environment}

/-- An encoded normalized sampler is a law answer at the environments its
encoding reaches, with the same code. -/
@[macro_inline, trust_claim] def toLaw
    (answer : Encoded.ChurchNormalizedAnswer parameters environment result grade program encoding) :
    Core.Law.LawAnswer
      (normalizedAt (Exact.Encoded.lawEncoding encoding.measurable) ty)
      (program.weaken (.real .nonneg)) where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨source, kernel, satisfied, ⟨sampler, delivered⟩⟩ := Exact.Plan.law_view
      (encode := (Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode)
      (measurable :=
        (Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).measurable)
      answer
    refine ⟨_, _, Core.Law.lawDenotation _ source.safe, fun point guard => ?_,
      ⟨sampler.safe, rfl⟩⟩
    obtain ⟨total, x⟩ := point
    obtain ⟨mass, ready⟩ := guard
    show _ = SFinite.rescale _ _
    subst delivered
    apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin result
    have target : source.kernel
          ((Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode (x, total)) =
        Ch.Meaning.FirstOrder.Values.lawMeasure .sfin result
          (Laws.embed grade (space ty) (meaning (program.weaken (.real .nonneg)) source.safe
            (total, Exact.Encoded.lawEncoding encoding.measurable x))) := by
      rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
      rfl
    have drawn : sampler.kernel
          ((Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode (x, total)) =
        Ch.Meaning.FirstOrder.Values.lawMeasure .sfin result
          (Laws.embed .prob (space ty) (meaning answer.exhibit sampler.safe
            (total, Exact.Encoded.lawEncoding encoding.measurable x))) := by
      rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
      rfl
    have viewed := (Exact.Normalized.Kernel.normalizable_iff result _).mpr ready
    have held := satisfied (x, total)
      ((congrArg (fun measure => measure Set.univ) target).trans
        ((Exact.Normalized.Kernel.lawMeasure_univ result _).trans mass))
      (target ▸ viewed)
    rw [Exact.Normalized.Kernel.lawMeasure_rescale result _ viewed]
    exact drawn.symm.trans (held.trans (Measure.normalize_congr target _ _))

/-- A law answer at the environments a first-order encoding reaches is an
encoded normalized sampler, with the same code. -/
@[macro_inline, trust_claim] def ofLaw
    (answer : Core.Law.LawAnswer
      (normalizedAt (Exact.Encoded.lawEncoding encoding.measurable) ty)
      (program.weaken (.real .nonneg))) :
    Encoded.ChurchNormalizedAnswer parameters environment result grade program encoding where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨sourceSafe, target⟩ :=
      (Core.Law.sem_churchLaw_iff (program.weaken (.real .nonneg)) answer.target).mp
        answer.denotation
    obtain ⟨samplerSafe, law⟩ := answer.realization
    have satisfied := answer.satisfaction
    rw [target, law] at satisfied
    let source : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (.real .nonneg) environment) result
        (program.weaken (.real .nonneg)) := ⟨sourceSafe⟩
    let sampler : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (.real .nonneg) environment) result
        answer.exhibit := ⟨samplerSafe⟩
    refine Exact.Plan.law_view_of
      (encode := (Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode)
      (measurable :=
        (Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).measurable)
      source ⟨sampler.kernel.precomp _ _, fun point mass defined => ?_, sampler, rfl⟩
    have reading : source.kernel
          ((Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode point) =
        Ch.Meaning.FirstOrder.Values.lawMeasure .sfin result
          (Laws.embed grade (space ty) (meaning (program.weaken (.real .nonneg)) sourceSafe
            (point.2, Exact.Encoded.lawEncoding encoding.measurable point.1))) := by
      rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
      rfl
    have drawn : sampler.kernel
          ((Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode point) =
        Ch.Meaning.FirstOrder.Values.lawMeasure .sfin result
          (Laws.embed .prob (space ty) (meaning answer.exhibit samplerSafe
            (point.2, Exact.Encoded.lawEncoding encoding.measurable point.1))) :=
      (Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply sampler _).trans
        (Ch.Meaning.FirstOrder.Values.lawMeasure_embed .prob result _).symm
    have viewed : Measure.IsNormalizable (Ch.Meaning.FirstOrder.Values.lawMeasure .sfin result
        (Laws.embed grade (space ty) (meaning (program.weaken (.real .nonneg)) sourceSafe
          (point.2, Exact.Encoded.lawEncoding encoding.measurable point.1)))) :=
      reading ▸ defined
    have held : _ = SFinite.rescale _ _ := satisfied (point.2, point.1)
      ⟨(Exact.Normalized.Kernel.lawMeasure_univ result _).symm.trans
          ((congrArg (fun measure => measure Set.univ) reading).symm.trans mass),
        (Exact.Normalized.Kernel.normalizable_iff result _).mp viewed⟩
    exact drawn.trans ((congrArg (Ch.Meaning.FirstOrder.Values.lawMeasure .sfin result) held).trans
      ((Exact.Normalized.Kernel.lawMeasure_rescale result _ viewed).trans
        (Measure.normalize_congr reading.symm _ _)))

/-- `ofLaw` at a named carrier: the first-order reading of a law answer. -/
@[macro_inline, trust_claim] abbrev toKernel (result : Ch.Syntax.FirstOrder ty)
    (answer : Core.Law.LawAnswer
      (normalizedAt (Exact.Encoded.lawEncoding encoding.measurable) ty)
      (program.weaken (.real .nonneg))) :
    Encoded.ChurchNormalizedAnswer parameters environment result grade program encoding :=
  ofLaw answer

end RePPL.Inference.Exact.Blocks.ExactBlock.Law

namespace RePPL.Inference.Exact.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

abbrev NormalizedAnswer (program : Code context grade ty) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer
    (Normalized.Law.normalizedAt encoding.encode ty) (program.weaken (.real .nonneg))

end RePPL.Inference.Exact.Parameters
