module

public import RePPL.Inference.Exact.Scalar
public import RePPL.Inference.Exact.Integral.Law
public import RePPL.Inference.Exact.Encoded.LawHelpers
meta import Trust.Claim

@[expose] public section

/-!
# An integral at the law, and its encoded view

The authority for an exact integral is the law request at an encoding
(`Encoded.IntegralAnswer`). Its first-order reading, the kernel answer
`Plan.ChurchIntegralAnswer`, is the same answer in both directions and with
the same scalar code (`toLaw`, `ofLaw`), and with the same witness
(`toLaw_witness`, `ofLaw_witness`).

A rule proved on kernels states the law form and crosses: `atLaw` carries a
kernel answer to a law integrand, `view` reads a law answer at a kernel
integrand, and `massToLaw` and `massToKernel` are the two at the constant one,
which needs no measurability premise.

The integrand is read through the carrier's reading one way
(`integrand ∘ toAtomic`) and its embedding the other (`f ∘ ofAtomic`), and
the integral is carried by the change of variables along it
(`Measure.lintegral_map`). That needs the integrand measurable, the bridge's
one premise.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Integral.Kernel

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Exact.Law.Continuous.Law (Scalar IntegralAnswer)

variable {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Ch.Syntax.Core.Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : MeasurableMap source e.space encode}

/-- An encoded integral answer is a law answer at the environments its
encoding reaches, with the same scalar code and the integrand read through
the carrier's reading. -/
@[macro_inline, trust_claim] def toLaw {integrand : τ.denote Ch.Carrier.Base.base → ENNReal}
    (answer : Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p integrand)
    (integrandMeasurable : ENNRealMeasurable o.space integrand) :
    IntegralAnswer (Exact.Encoded.lawEncoding measurable) p
      (fun value => integrand (Ch.Meaning.Space.Comparison.toAtomic o value)) where
  exhibit := Scalar.ofChurchValue answer.exhibit
  holds := by
    obtain ⟨program, value, integral, realized⟩ := Exact.Plan.law_view answer
    refine ⟨_, value, Core.Law.lawDenotation p program.safe, fun x => ?_, fun x => ?_⟩
    · have held := integral x
      rw [Kernel.precomp_apply,
        Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← lawMeasure_embed, lawMeasure_eq] at held
      exact (Measure.lintegral_map _ _ (toAtomic_measurable o) integrandMeasurable).symm.trans held
    · exact (congrArg ENNReal.finite (Scalar.ofChurchValue_eval answer.exhibit (encode x))).trans
        (realized x)

/-- A law answer at the environments a first-order encoding reaches is an
encoded integral answer, with the same scalar code and the integrand read
through the carrier's embedding. -/
@[macro_inline, trust_claim] def ofLaw {f : (space τ).Carrier → ENNReal}
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p f)
    (integrandMeasurable : ENNRealMeasurable (QuasiBorel.Space.toMeasurable (space τ)) f) :
    Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p
      (fun atom => f (Ch.Meaning.Space.Comparison.ofAtomic o atom)) where
  exhibit := answer.exhibit.toChurchValue e
  holds := by
    obtain ⟨sourceSafe, target⟩ :=
      (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
    have realized := answer.realization
    have satisfied := answer.satisfaction
    rw [target] at satisfied
    let program : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p := ⟨sourceSafe⟩
    refine Exact.Plan.law_view_of program ⟨answer.witness, fun x => ?_, fun x => ?_⟩
    · rw [Kernel.precomp_apply,
        Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← lawMeasure_embed, lawMeasure_eq]
      refine (Measure.lintegral_map _ _ (toAtomic_measurable o)
        (ENNRealMeasurable.comp integrandMeasurable (ofAtomic_measurable o))).trans ?_
      refine Eq.trans (Measure.lintegral_congr _ fun value => ?_) (satisfied x)
      exact congrArg f (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o value)
    · exact (congrArg ENNReal.finite (Scalar.toChurchValue_eval e answer.exhibit (encode x))).trans
        (realized x)

/-- The law answer's witness is the encoded answer's: one scalar realizes
both. -/
@[trust_claim] theorem toLaw_witness {integrand : τ.denote Ch.Carrier.Base.base → ENNReal}
    (answer : Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p integrand)
    (integrandMeasurable : ENNRealMeasurable o.space integrand) :
    (toLaw answer integrandMeasurable).witness = answer.witness :=
  funext fun x => ((toLaw answer integrandMeasurable).realization x).symm.trans
    ((congrArg ENNReal.finite (Scalar.ofChurchValue_eval answer.exhibit (encode x))).trans
      (answer.realization x))

/-- The encoded answer's witness is the law answer's: one scalar realizes
both. -/
@[trust_claim] theorem ofLaw_witness {f : (space τ).Carrier → ENNReal}
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p f)
    (integrandMeasurable : ENNRealMeasurable (QuasiBorel.Space.toMeasurable (space τ)) f) :
    (ofLaw (e := e) (o := o) answer integrandMeasurable).witness = answer.witness :=
  funext fun x => ((ofLaw (e := e) (o := o) answer integrandMeasurable).realization x).symm.trans
    ((congrArg ENNReal.finite (Scalar.toChurchValue_eval e answer.exhibit (encode x))).trans
      (answer.realization x))

/-- A kernel answer for a law integrand read through the carrier's embedding
is the law answer for that integrand. -/
@[macro_inline, trust_claim] def atLaw {f : (space τ).Carrier → ENNReal}
    (answer : Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p
      (fun atom => f (Ch.Meaning.Space.Comparison.ofAtomic o atom)))
    (integrandMeasurable : ENNRealMeasurable (QuasiBorel.Space.toMeasurable (space τ)) f) :
    IntegralAnswer (Exact.Encoded.lawEncoding measurable) p f :=
  Exact.Integral.Law.reintegrand
    (toLaw answer (ENNRealMeasurable.comp integrandMeasurable (ofAtomic_measurable o)))
    fun value => congrArg f (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o value)

/-- `ofLaw` at a named carrier: the first-order reading of a law answer. -/
@[macro_inline, trust_claim] abbrev toKernel (o : Ch.Syntax.FirstOrder τ)
    {f : (space τ).Carrier → ENNReal}
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p f)
    (integrandMeasurable : ENNRealMeasurable (QuasiBorel.Space.toMeasurable (space τ)) f) :
    Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p
      (fun atom => f (Ch.Meaning.Space.Comparison.ofAtomic o atom)) :=
  ofLaw answer integrandMeasurable

/-- A law answer whose integrand is a kernel integrand read through the
carrier's reading is the kernel answer for that integrand. -/
@[macro_inline, trust_claim] def view (o : Ch.Syntax.FirstOrder τ)
    {integrand : τ.denote Ch.Carrier.Base.base → ENNReal}
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p
      (fun value => integrand (Ch.Meaning.Space.Comparison.toAtomic o value)))
    (integrandMeasurable : ENNRealMeasurable o.space integrand) :
    Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p integrand where
  exhibit := answer.exhibit.toChurchValue e
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := (ofLaw (e := e) (o := o) answer
      (ENNRealMeasurable.comp integrandMeasurable (toAtomic_measurable o))).holds
    refine ⟨target, witness, denotes, (Core.Request.pullback_sat _ _ _ _).mpr fun x => ?_, realizes⟩
    refine Eq.trans (Measure.lintegral_congr _ fun atom => ?_)
      ((Core.Request.pullback_sat _ _ _ _).mp satisfied x)
    exact (congrArg integrand (Ch.Meaning.Space.Comparison.toAtomic_ofAtomic o atom)).symm

/-- A kernel mass answer is the law mass answer, with the same scalar. -/
@[macro_inline, trust_claim] def massToLaw
    (answer : Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p
      (fun _ => ENNReal.one)) :
    IntegralAnswer (Exact.Encoded.lawEncoding measurable) p (fun _ => ENNReal.one) :=
  toLaw (integrand := fun _ => ENNReal.one) answer (ENNRealMeasurable.constant o.space ENNReal.one)

/-- The first-order reading of a law mass answer at a named carrier. -/
@[macro_inline, trust_claim] def massToKernel (o : Ch.Syntax.FirstOrder τ)
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p (fun _ => ENNReal.one)) :
    Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p (fun _ => ENNReal.one) :=
  ofLaw (f := fun _ => ENNReal.one) answer
    (ENNRealMeasurable.constant (QuasiBorel.Space.toMeasurable (space τ)) ENNReal.one)

/-- The mass reading's witness is the law answer's. -/
@[trust_claim] theorem massToKernel_witness (o : Ch.Syntax.FirstOrder τ)
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p (fun _ => ENNReal.one)) :
    (massToKernel (e := e) o answer).witness = answer.witness :=
  ofLaw_witness answer _

/-- The delivered Mass scalar's raw evaluation is the source's total measure
under every first-order interpretation, at every parameter the answer
encodes. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Encoded.MassAnswer.correct_eval
    {encoding : Exact.Encoded.Encoding source e}
    (answer : Exact.Encoded.MassAnswer source e p encoding)
    (interpretation : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p) (parameter : α) :
    ENNReal.finite ((answer.exhibit.toChurchValue e).eval (encoding.encode parameter)) =
      interpretation.kernel (encoding.encode parameter) Measure.Set.univ := by
  let read := massToKernel (e := e) o answer
  show ENNReal.finite (read.exhibit.eval (encoding.encode parameter)) = _
  rw [read.realization, ← read.satisfaction parameter,
    Exact.Plan.law_target_reading_apply read interpretation parameter, Measure.lintegral_const,
    ENNReal.one_mul]

/-- The delivered Mass scalar means the source's total measure under every
first-order interpretation, at every parameter the answer encodes. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Encoded.MassAnswer.correct
    {encoding : Exact.Encoded.Encoding source e}
    (answer : Exact.Encoded.MassAnswer source e p encoding)
    (interpretation : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p) (parameter : α) :
    ENNReal.finite
        (answer.exhibit.eval (Exact.Encoded.lawEncoding encoding.measurable parameter)) =
      interpretation.kernel (encoding.encode parameter) Measure.Set.univ :=
  (congrArg ENNReal.finite
    (Scalar.toChurchValue_eval e answer.exhibit (encoding.encode parameter))).symm.trans
    (answer.correct_eval interpretation parameter)

/-- An observable's law integrand at a carried value is its integrand on the
carrier. -/
@[trust_claim] theorem lawIntegrand_ofAtomic (o : Ch.Syntax.FirstOrder τ)
    (observable : Ch.Syntax.Core.Val [τ] (.real .nonneg))
    (pure : Ch.Syntax.Core.Pure observable) (atom : τ.denote Ch.Carrier.Base.base) :
    Exact.Encoded.Observable.lawIntegrand observable pure
        (Ch.Meaning.Space.Comparison.ofAtomic o atom) =
      Exact.Encoded.Observable.churchIntegrand observable pure atom :=
  congrArg ENNReal.finite
    (Scalar.eval_ofAtomic (Ch.Carrier.Space.FirstOrderContext.cons o .nil) ⟨observable, pure⟩
      (atom, ()))

/-- An observable's integrand on a first-order carrier is measurable: its pure
code is, read beside the empty environment. -/
@[trust_claim] theorem churchIntegrand_measurable (o : Ch.Syntax.FirstOrder τ)
    (observable : Ch.Syntax.Core.Val [τ] (.real .nonneg))
    (pure : Ch.Syntax.Core.Pure observable) :
    ENNRealMeasurable o.space (Exact.Encoded.Observable.churchIntegrand observable pure) := by
  have paired : MeasurableMap o.space
      (Ch.Carrier.Space.FirstOrderContext.cons o Ch.Carrier.Space.FirstOrderContext.nil).space
      (fun outcome => (outcome, ())) :=
    Measure.Space.pair_measurable (MeasurableMap.identity o.space)
      (MeasurableMap.constant o.space _ ())
  exact Probability.Inference.finite_weight_measurable (MeasurableMap.comp
    ((⟨observable, pure⟩ : Scalar [τ]).toChurchValue
      (Ch.Carrier.Space.FirstOrderContext.cons o .nil)).evidence.measurable paired)

/-- The first-order reading of an observable's integral answer: the kernel
answer for the observable's integrand on the carrier, with the same scalar. -/
@[macro_inline, trust_claim] def observableToKernel (o : Ch.Syntax.FirstOrder τ)
    {observable : Ch.Syntax.Core.Val [τ] (.real .nonneg)}
    {pure : Ch.Syntax.Core.Pure observable}
    (answer : IntegralAnswer (Exact.Encoded.lawEncoding measurable) p
      (Exact.Encoded.Observable.lawIntegrand observable pure)) :
    Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p
      (Exact.Encoded.Observable.churchIntegrand observable pure) where
  exhibit := answer.exhibit.toChurchValue e
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := (ofLaw (e := e) (o := o) answer
      (Exact.Encoded.Observable.lawIntegrand_measurable observable pure)).holds
    refine ⟨target, witness, denotes, (Core.Request.pullback_sat _ _ _ _).mpr fun x => ?_, realizes⟩
    refine Eq.trans (Measure.lintegral_congr _ fun atom => ?_)
      ((Core.Request.pullback_sat _ _ _ _).mp satisfied x)
    exact (lawIntegrand_ofAtomic o observable pure atom).symm

/-- A kernel answer for an observable's integrand on the carrier is the
observable's integral answer, with the same scalar. -/
@[macro_inline, trust_claim] def observableToLaw
    {observable : Ch.Syntax.Core.Val [τ] (.real .nonneg)}
    {pure : Ch.Syntax.Core.Pure observable}
    (answer : Exact.Plan.ChurchIntegralAnswer source e o encode measurable g p
      (Exact.Encoded.Observable.churchIntegrand observable pure)) :
    IntegralAnswer (Exact.Encoded.lawEncoding measurable) p
      (Exact.Encoded.Observable.lawIntegrand observable pure) :=
  Exact.Integral.Law.reintegrand (toLaw answer (churchIntegrand_measurable o observable pure))
    fun value =>
      ((lawIntegrand_ofAtomic o observable pure _).symm).trans
        (congrArg (Exact.Encoded.Observable.lawIntegrand observable pure)
          (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o value))

end RePPL.Inference.Exact.Integral.Kernel
