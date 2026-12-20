module

public import RePPL.Inference.Density.Law
public import RePPL.Inference.Exact.Scalar
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Exact.Encoded.LawHelpers
public import RePPL.Ch.Meaning.FirstOrder.Measure
meta import Trust.Claim

@[expose] public section

/-!
# Encoded density answers, read at the law

This module is migration scaffolding: it goes when the encoded density
answers do.

An encoded density answer (`Plan.ChurchDensityAnswer`, or the code form
`Deterministic.ChurchDensityCodeAnswer`) is a law answer at its encoding,
with the same exhibit (`toLaw`, `codeToLaw`), and the code form's density
is the encoded answer's at each value's atomic reading (`codeToLaw_witness`). The kernel reference becomes
the law each of its measures stands for (`lawReference`, through
`FirstOrder.Values.ofMeasure`), which needs it s-finite at every parameter
and nothing else. The jointly measurable density becomes one weight over
values and parameters (`atomicDensity`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Kernel

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Density.Law (densityAt densityCodeAt sectionWeight)
open Exact.Law.Continuous.Law (Scalar)

variable {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Ch.Syntax.Core.Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : MeasurableMap source e.space encode}
  {ν : Kernel source o.space}

/-- The law reference a kernel reference stands for, at each parameter. -/
noncomputable def lawReference (o : Ch.Syntax.FirstOrder τ) (ν : Kernel source o.space)
    (finite : ∀ x, Measure.SFinite (ν x)) (x : α) : SFinite.Law (space τ) :=
  ofMeasure o (ν x) (finite x)

/-- A density jointly measurable over parameters and the carrier, as one
weight over values and parameters. -/
noncomputable def atomicDensity (o : Ch.Syntax.FirstOrder τ)
    (density : α → τ.denote Ch.Carrier.Base.base → ENNReal)
    (densityMeasurable :
      ENNRealMeasurable (Measure.Space.product source o.space) (fun pair => density pair.1 pair.2)) :
    Hom (Space.product (space τ) (Space.ofMeasurable Measure.Real.borel source))
      SFinite.weightSpace where
  toFun := fun pair => density pair.2 (Ch.Meaning.Space.Comparison.toAtomic o pair.1)
  map_random := by
    intro random accepted
    exact (densityMeasurable.comp (Measure.Space.pair_measurable
      accepted.2
      (Measure.MeasurableMap.comp (toAtomic_measurable o)
        (Space.random_measurable accepted.1)))).measurableMap

/-- A program whose kernel has a density against a kernel reference has, at
the law, that density's weight against the reference's law. -/
@[trust_claim] theorem weight_of_density
    (program : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p)
    (finite : ∀ x, Measure.SFinite (ν x))
    (density : α → τ.denote Ch.Carrier.Base.base → ENNReal)
    (densityMeasurable :
      ENNRealMeasurable (Measure.Space.product source o.space) (fun pair => density pair.1 pair.2))
    (x : α)
    (isDensity : Measure.IsDensity ((program.kernel.precomp encode measurable) x) (ν x)
      (density x)) :
    Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (space τ))
        (Ch.Meaning.Safe.Meaning.meaning p program.safe)
        (Exact.Encoded.lawEncoding measurable x) =
      SFinite.weight (sectionWeight (atomicDensity o density densityMeasurable) x)
        (lawReference o ν finite x) := by
  apply lawMeasure_injective .sfin o
  have held := isDensity
  rw [Kernel.precomp_apply,
    Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    ← lawMeasure_embed] at held
  rw [lawMeasure_weight]
  change _ = (lawMeasure .sfin o (ofMeasure o (ν x) (finite x))).withDensity _
  rw [lawMeasure_ofMeasure]
  refine held.trans (congrArg (ν x).withDensity (funext fun atom => ?_))
  exact (congrArg (density x) (Ch.Meaning.Space.Comparison.toAtomic_ofAtomic o atom)).symm

/-- An encoded density answer is a law answer at its encoding, with the same
scalar code, against the law of its reference. -/
@[macro_inline, trust_claim] def toLaw
    (answer : Exact.Plan.ChurchDensityAnswer source e o encode measurable g p ν)
    (finite : ∀ x, Measure.SFinite (ν x)) :
    Core.Law.LawAnswer
      (densityAt (Exact.Encoded.lawEncoding measurable) τ (lawReference o ν finite)) p where
  exhibit := Scalar.ofChurchValue answer.exhibit
  holds := by
    obtain ⟨program, density, ⟨densityMeasurable, isDensity⟩, realized⟩ :=
      Exact.Plan.law_view answer
    refine ⟨_, atomicDensity o density densityMeasurable,
      Core.Law.lawDenotation p program.safe,
      fun x => weight_of_density program finite density densityMeasurable x (isDensity x),
      fun x value => ?_⟩
    have point : ofAtomicEnvironmentHom (Ch.Carrier.Space.FirstOrderContext.cons o e)
          (Ch.Meaning.Space.Comparison.toAtomic o value, encode x) =
        (value, Exact.Encoded.lawEncoding measurable x) :=
      Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o value) rfl
    exact (congrArg
        (fun point => ENNReal.finite ((Scalar.ofChurchValue answer.exhibit).eval point))
        point.symm).trans
      ((congrArg ENNReal.finite (Scalar.ofChurchValue_eval answer.exhibit _)).trans
        (realized x (Ch.Meaning.Space.Comparison.toAtomic o value)))

/-- An encoded density answer one value deeper is a law answer at the law
encoding extended by that value, against its reference read at the value's
atom. -/
@[macro_inline, trust_claim] def toLawExtended {current : Ch.Syntax.Type.Ty}
    (carrier : Ch.Syntax.FirstOrder current) {encoding : Exact.Encoded.Encoding source e}
    {program : Ch.Syntax.Core.Code (current :: Γ) g τ}
    {reference : Kernel (Measure.Space.product source carrier.space) o.space}
    (answer : Exact.Encoded.ChurchDensityAnswer (Measure.Space.product source carrier.space)
      (Ch.Carrier.Space.FirstOrderContext.cons carrier e) o g program reference
      (Exact.Encoded.Encoding.extend carrier (inner := encoding)))
    (finite : ∀ x, Measure.SFinite (reference x)) :
    Core.Law.LawAnswer
      (densityAt (Weighted.Law.extendEncoding current
          (Exact.Encoded.lawEncoding encoding.measurable)) τ
        fun point => lawReference o reference finite
          (Exact.Encoded.atomicExtension carrier point))
      program :=
  Density.Law.reindex (Exact.Encoded.atomicExtension carrier)
    (Exact.Encoded.lawEncoding_extend carrier encoding)
    (toLaw answer finite)

/-- A first-order program's kernel read as a law reference is the program's
embedded QBS law at the law encoding. -/
@[trust_claim] theorem lawReference_firstOrder {ctx : Ch.Syntax.Core.Ctx} {gp : Ch.Syntax.Type.Grade}
    {ty : Ch.Syntax.Type.Ty} {env : Ch.Carrier.Space.FirstOrderContext ctx}
    {res : Ch.Syntax.FirstOrder ty} {β : Type} {param : Measure.Space β}
    {enc : β → Ch.Syntax.Core.Env Ch.Carrier.Base.base ctx}
    (meas : MeasurableMap param env.space enc)
    {refProg : Ch.Syntax.Core.Code ctx gp ty}
    (programMeaning : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation env res refProg)
    (finite : ∀ x, Measure.SFinite ((programMeaning.kernel.precomp enc meas) x))
    (x : β) :
    lawReference res (programMeaning.kernel.precomp enc meas) finite x =
      Ch.Meaning.Space.Monad.Laws.embed gp (space ty)
        (Ch.Meaning.Safe.Meaning.meaning refProg programMeaning.safe
          (Exact.Encoded.lawEncoding meas x)) := by
  apply lawMeasure_injective .sfin res
  rw [lawReference, lawMeasure_ofMeasure, Kernel.precomp_apply,
    Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    ← lawMeasure_embed]
  rfl

/-- An encoded density answer against a first-order program's kernel is a law
answer against the program's embedded QBS law. -/
@[macro_inline, trust_claim] def toLawFirstOrder {gp : Ch.Syntax.Type.Grade}
    {refProg : Ch.Syntax.Core.Code Γ gp τ}
    (programMeaning : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o refProg)
    (answer : Exact.Plan.ChurchDensityAnswer source e o encode measurable g p
      (programMeaning.kernel.precomp encode measurable)) :
    Core.Law.LawAnswer
      (densityAt (Exact.Encoded.lawEncoding measurable) τ
        (fun x => Ch.Meaning.Space.Monad.Laws.embed gp (space τ)
          (Ch.Meaning.Safe.Meaning.meaning refProg programMeaning.safe
            (Exact.Encoded.lawEncoding measurable x)))) p :=
  let finite : ∀ x, Measure.SFinite ((programMeaning.kernel.precomp encode measurable) x) :=
    fun x => (programMeaning.kernel_isSFinite.precomp encode measurable).measure x
  Density.Law.congrRef (lawReference_firstOrder measurable programMeaning finite)
    (toLaw answer finite)

/-- An encoded density answer one value deeper against a first-order step
program's kernel is a law answer against the step's QBS section law. -/
@[macro_inline, trust_claim] def toLawExtendedFirstOrder
    {current : Ch.Syntax.Type.Ty} (carrier : Ch.Syntax.FirstOrder current)
    {encoding : Exact.Encoded.Encoding source e}
    {program : Ch.Syntax.Core.Code (current :: Γ) g τ}
    {gp : Ch.Syntax.Type.Grade} {refProg : Ch.Syntax.Core.Code (current :: Γ) gp τ}
    (programMeaning : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons carrier e) o refProg)
    (answer : Exact.Encoded.ChurchDensityAnswer (Measure.Space.product source carrier.space)
      (Ch.Carrier.Space.FirstOrderContext.cons carrier e) o g program
      (programMeaning.kernel.precomp (Exact.Encoded.Encoding.extend carrier (inner := encoding)).encode
        (Exact.Encoded.Encoding.extend carrier (inner := encoding)).measurable)
      (Exact.Encoded.Encoding.extend carrier (inner := encoding))) :
    Core.Law.LawAnswer
      (densityAt (Weighted.Law.extendEncoding current
          (Exact.Encoded.lawEncoding encoding.measurable)) τ
        fun point => Exact.Law.sectionLaw
          (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed gp (space τ))
            (Ch.Meaning.Safe.Meaning.meaning refProg programMeaning.safe))
          (Exact.Encoded.lawEncoding encoding.measurable point.2) point.1) program :=
  let finite : ∀ y, Measure.SFinite
      ((programMeaning.kernel.precomp
        (Exact.Encoded.Encoding.extend carrier (inner := encoding)).encode
        (Exact.Encoded.Encoding.extend carrier (inner := encoding)).measurable) y) :=
    fun y => (programMeaning.kernel_isSFinite.precomp _ _).measure y
  Density.Law.congrRef (fun point => by
    refine (lawReference_firstOrder
      (Exact.Encoded.Encoding.extend carrier (inner := encoding)).measurable
      programMeaning finite _).trans ?_
    exact congrArg (fun env => Ch.Meaning.Space.Monad.Laws.embed gp (space τ)
      (Ch.Meaning.Safe.Meaning.meaning refProg programMeaning.safe env))
      (Exact.Encoded.lawEncoding_extend carrier encoding point))
    (toLawExtended carrier answer finite)

/-- Code whose first-order kernel is a point mass at a weight has, at the
law, the Dirac law at that weight. -/
@[trust_claim] theorem unit_of_dirac {code : Ch.Syntax.Core.Code (τ :: Γ) .prob (.real .nonneg)}
    (step : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons o e) (.real .nonneg) code)
    (x : α) (value : (space τ).Carrier) (weight : (space (.real .nonneg)).Carrier)
    (delta : step.kernel (Exact.Deterministic.densityEncode encode
        (x, Ch.Meaning.Space.Comparison.toAtomic o value)) =
      Measure.dirac (Ch.Syntax.FirstOrder.real .nonneg).space weight) :
    Ch.Meaning.Safe.Meaning.meaning code step.safe
        (value, Exact.Encoded.lawEncoding measurable x) =
      Ch.Meaning.Space.Monad.Laws.unit .prob (space (.real .nonneg)) weight := by
  have point : ofAtomicEnvironmentHom (Ch.Carrier.Space.FirstOrderContext.cons o e)
        (Ch.Meaning.Space.Comparison.toAtomic o value, encode x) =
      (value, Exact.Encoded.lawEncoding measurable x) :=
    Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic o value) rfl
  apply lawMeasure_injective .prob (.real .nonneg)
  have held := delta
  rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply] at held
  rw [← point]
  refine held.trans ?_
  rw [← lawMeasure_embed, Ch.Meaning.Space.Laws.embed_unit]
  exact (Ch.Meaning.Retry.WithinKernel.lawMeasure_unit (.real .nonneg) _).symm

/-- An encoded density-code answer is a law answer at its encoding, with the
same code, against the law of its reference. -/
@[macro_inline, trust_claim] def codeToLaw
    (answer : Exact.Deterministic.ChurchDensityCodeAnswer source e o encode measurable g p ν)
    (finite : ∀ x, Measure.SFinite (ν x)) :
    Core.Law.LawAnswer
      (densityCodeAt (Exact.Encoded.lawEncoding measurable) τ (lawReference o ν finite))
      p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨program, density, ⟨densityMeasurable, isDensity⟩, weight, ⟨code, deltas⟩, agreement⟩ :=
      Exact.Plan.law_view answer
    refine ⟨_, atomicDensity o density densityMeasurable,
      Core.Law.lawDenotation p program.safe,
      fun x => weight_of_density program finite density densityMeasurable x (isDensity x),
      code.safe, fun x value =>
        ⟨weight (x, Ch.Meaning.Space.Comparison.toAtomic o value),
          unit_of_dirac code x value _ (deltas (x, Ch.Meaning.Space.Comparison.toAtomic o value)),
          agreement x (Ch.Meaning.Space.Comparison.toAtomic o value)⟩⟩

/-- The law answer's density, read at a parameter, is the encoded answer's at
each value's atomic reading: both are the finite value of the weight the one
code delivers. -/
@[trust_claim] theorem codeToLaw_witness
    (answer : Exact.Deterministic.ChurchDensityCodeAnswer source e o encode measurable g p ν)
    (finite : ∀ x, Measure.SFinite (ν x)) (value : (space τ).Carrier) (x : α) :
    sectionWeight (codeToLaw answer finite).witness x value =
      answer.witness x (Ch.Meaning.Space.Comparison.toAtomic o value) := by
  obtain ⟨weight, ⟨code, deltas⟩, agreement⟩ := answer.realization
  exact (Density.Law.codeDelivery_witness (codeToLaw answer finite).realization
      (unit_of_dirac code x value _
        (deltas (x, Ch.Meaning.Space.Comparison.toAtomic o value)))).trans
    (agreement x (Ch.Meaning.Space.Comparison.toAtomic o value))

end RePPL.Inference.Density.Kernel
