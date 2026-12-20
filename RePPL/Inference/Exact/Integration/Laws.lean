module

public import RePPL.Inference.Exact.Integration.Relation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Compatibility rules of the integrator relation

One rule per construct the integrator translation covers: each relates the
source meaning of the construct to the operator its translation denotes,
given related children. Variables, abstraction, application and pairs follow
from the shape of the relation. A continuation agrees with its test only on a
support of the law, a measurable set of full measure. A return's Dirac law has
its point in every support. An expectation block or a score integrates through
`mass_bind`, and integrands that agree on a support have one integral
(`lintegral_support`). Sequencing is quasi-Borel Fubini
(`SFinite.integral_bind`): the inner integral is again a test because
`SFinite.integral` is a morphism jointly in test and law. The source's support
is the set of its values whose body puts no mass off the result's support
(`SFinite.bind_null_kernel`), cut down to where the body is related
(`integrates_bind`).
-/

namespace RePPL.Inference.Exact.Integration.Laws

open RePPL.Ch
open Probability Probability.QuasiBorel

/-- Integrands that agree on a set of full measure have one integral. -/
@[trust_claim] theorem lintegral_support
    {domain : QuasiBorel.Space Meaning.Space.Types.randomSource} (law : SFinite.Law domain)
    {support : Measure.Set domain.Carrier}
    (full : law.val (Measure.Set.complement support) = Real.ENNReal.zero)
    {left right : domain.Carrier → Real.ENNReal}
    (agree : ∀ value, support value → left value = right value) :
    Measure.lintegral law.val left = Measure.lintegral law.val right :=
  Measure.lintegral_congr_ae (Measure.Measure.NullSet.mono full fun value differ =>
    fun inside => differ (agree value inside))

/-- A Dirac law puts no mass off a measurable set only when its point lies in
the set. -/
@[trust_claim] theorem pure_mem {domain : QuasiBorel.Space Meaning.Space.Types.randomSource}
    {point : domain.Carrier} {support : Measure.Set domain.Carrier}
    (measurable : domain.toMeasurable.Measurable support)
    (full : (SFinite.pure domain point).val (Measure.Set.complement support) = Real.ENNReal.zero) :
    support point := Classical.byContradiction fun outside => by
  rw [SFinite.pure_val,
    Measure.Measure.dirac_apply_of_mem domain.toMeasurable point
      (set := Measure.Set.complement support) (domain.toMeasurable.complement measurable)
      outside] at full
  exact Real.ENNReal.one_ne_zero full

/-- A relation survives replacing its source by a morphism equal to it at
every environment. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.Related.of_source
    {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {source source' : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Values.judgmentSpace judgment)}
    {target : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Values.judgmentSpace (Relation.integratorJudgment judgment))}
    (related : Relation.Related source target) (same : ∀ input, source' input = source input) :
    Relation.Related source' target := by
  intro input image environment
  rw [same input]
  exact related input image environment

/-- Related environments look up related values. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Integration.Relation.IRel.lookup :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var context ty) →
      (input : (Meaning.Space.Types.environment context).Carrier) →
      (image : (Meaning.Space.Types.environment (Relation.integratorContext context)).Carrier) →
      Relation.IEnvRel context input image →
      Relation.IRel ty (Meaning.Space.Types.lookup boundVar input)
        (Meaning.Space.Types.lookup (Relation.integratorVar boundVar) image)
  | _, _, .head, _, _, related => related.1
  | _, _, .tail boundVar, input, image, related =>
      Relation.IRel.lookup boundVar input.2 image.2 related.2

@[trust_claim] theorem related_var {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var context ty) :
    Relation.Related (judgment := .val ty) (Meaning.Space.Types.lookup boundVar)
      (Meaning.Space.Types.lookup (Relation.integratorVar boundVar)) :=
  fun input image related => Relation.IRel.lookup boundVar input image related

@[trust_claim] theorem related_lam {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    {body : Hom (Meaning.Space.Types.environment (argument :: context))
      (Meaning.Space.Types.space result)}
    {body' : Hom
      (Meaning.Space.Types.environment (Relation.integratorContext (argument :: context)))
      (Meaning.Space.Types.space (Relation.integrator result))}
    (related : Relation.Related (judgment := .val result) body body') :
    Relation.Related (judgment := .val (.arrow argument result))
      (Meaning.Space.Operations.abstractValue body)
      (Meaning.Space.Operations.abstractValue
        (parameter := Meaning.Space.Types.environment (Relation.integratorContext context))
        body') :=
  fun input image environment value translated argumentRelated =>
    related (value, input) (translated, image) ⟨argumentRelated, environment⟩

@[trust_claim] theorem related_app {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty}
    {function : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Types.space (.arrow argument result))}
    {function' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator (.arrow argument result)))}
    {value : Hom (Meaning.Space.Types.environment context) (Meaning.Space.Types.space argument)}
    {value' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator argument))}
    (functionRelated : Relation.Related (judgment := .val (.arrow argument result)) function
      function')
    (valueRelated : Relation.Related (judgment := .val argument) value value') :
    Relation.Related (judgment := .val result)
      (Hom.comp (Space.evaluate _ _) (Space.pair function value))
      (Hom.comp
        (Space.evaluate (Meaning.Space.Types.space (Relation.integrator argument))
          (Meaning.Space.Types.space (Relation.integrator result)))
        (Space.pair function' value')) :=
  fun input image environment =>
    functionRelated input image environment _ _ (valueRelated input image environment)

@[trust_claim] theorem related_pair {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty}
    {first : Hom (Meaning.Space.Types.environment context) (Meaning.Space.Types.space left)}
    {first' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator left))}
    {second : Hom (Meaning.Space.Types.environment context) (Meaning.Space.Types.space right)}
    {second' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator right))}
    (firstRelated : Relation.Related (judgment := .val left) first first')
    (secondRelated : Relation.Related (judgment := .val right) second second') :
    Relation.Related (judgment := .val (.product left right)) (Space.pair first second)
      (Space.pair first' second') :=
  fun input image environment =>
    ⟨firstRelated input image environment, secondRelated input image environment⟩

/-- Forcing a thunk value runs it: code relates as its thunk does. -/
@[trust_claim] theorem related_force {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {result : Syntax.Type.Ty}
    {thunk : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Types.space (.thunk grade result))}
    {thunk' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator (.thunk grade result)))}
    (related : Relation.Related (judgment := .val (.thunk grade result)) thunk thunk') :
    Relation.Related (judgment := .code grade result) thunk thunk' :=
  related

/-- A return relates to an operator that runs each continuation at a related
value. -/
@[trust_claim] theorem integrates_ret {ty : Syntax.Type.Ty}
    {value : (Meaning.Space.Types.space ty).Carrier}
    {translated : (Meaning.Space.Types.space (Relation.integrator ty)).Carrier}
    (related : Relation.IRel ty value translated)
    {operator : (Meaning.Space.Types.space (Relation.integrator (.thunk .prob ty))).Carrier}
    (same : ∀ continuation, operator continuation = continuation translated) :
    Relation.IRel (.thunk .prob ty) (Meaning.Space.Monad.Laws.unit .prob _ value) operator := by
  intro support measurable full test continuation agree
  change (Meaning.Space.Monad.Laws.embed .prob _ (Meaning.Space.Monad.Laws.unit .prob _ value)).val _ = _ at full
  rw [Meaning.Space.Laws.embed_unit] at full ⊢
  rw [same, ← SFinite.integral_apply, SFinite.integral_pure]
  exact agree _ (pure_mem measurable full) _ related

/-- A score relates to an operator that scores before running the unit
continuation. -/
@[trust_claim] theorem integrates_score
    {weight : (Meaning.Space.Types.space (.real .nonneg)).Carrier}
    {operator : (Meaning.Space.Types.space (Relation.integrator (.thunk .sfin .unit))).Carrier}
    (same : ∀ continuation,
      operator continuation =
        SFinite.bind (Meaning.Space.Primitive.scoreValue weight) continuation) :
    Relation.IRel (.thunk .sfin .unit) (Meaning.Space.Primitive.scoreValue weight) operator := by
  intro support _ full test continuation agree
  rw [same, SFinite.mass_bind]
  exact lintegral_support (Meaning.Space.Primitive.scoreValue weight) full fun point inside =>
    agree point inside point rfl

/-- The zero law relates to an operator of zero mass at every continuation. -/
@[trust_claim] theorem integrates_zero {ty : Syntax.Type.Ty}
    {operator : (Meaning.Space.Types.space (Relation.integrator (.thunk .sfin ty))).Carrier}
    (same : ∀ continuation,
      operator continuation = SFinite.zero (Meaning.Space.Types.space .unit)) :
    Relation.IRel (.thunk .sfin ty) (SFinite.zero (Meaning.Space.Types.space ty)) operator := by
  intro _ _ _ test continuation _
  change SFinite.mass _ (operator continuation) = Measure.lintegral (SFinite.zero (Meaning.Space.Types.space ty)).val test
  rw [same, SFinite.mass_zero, SFinite.zero_val, Measure.lintegral_zero_measure]

/-- A return integrates a continuation at the returned value. -/
@[trust_claim] theorem related_ret {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {value : Hom (Meaning.Space.Types.environment context) (Meaning.Space.Types.space result)}
    {value' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator result))}
    (related : Relation.Related (judgment := .val result) value value') :
    Relation.Related (judgment := .code .prob result)
      (Hom.comp (Meaning.Space.Monad.Laws.unit .prob _) value) (Relation.cpsReturn .prob value') :=
  fun input image environment => integrates_ret (related input image environment) fun _ => rfl

/-- An expectation block describes its law when `translate` relates every
value to its translation. -/
@[trust_claim] theorem integrates_expectation {ty : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    {translate : Hom (Meaning.Space.Types.space ty)
      (Meaning.Space.Types.space (Relation.integrator ty))}
    (translated : ∀ value, Relation.IRel ty value (translate value))
    (law : (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty)).Carrier) :
    Relation.IRel (.thunk grade ty) law (Relation.expectation grade translate law) := by
  intro support _ full test continuation agree
  rw [Relation.expectation_apply, SFinite.mass_bind]
  exact lintegral_support _ full fun value inside =>
    agree value inside (translate value) (translated value)

/-- A law read identically on both sides, such as a primitive at equal ground
arguments, relates to its expectation block. -/
@[trust_claim] theorem related_expectation {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty}
    {law : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty))}
    {law' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty))}
    (same : ∀ input image, Relation.IEnvRel context input image → law input = law' image)
    {translate : Hom (Meaning.Space.Types.space ty)
      (Meaning.Space.Types.space (Relation.integrator ty))}
    (translated : ∀ value, Relation.IRel ty value (translate value)) :
    Relation.Related (judgment := .code grade ty) law
      (Hom.comp (Relation.expectation grade translate) law') := by
  intro input image environment
  change Relation.IRel (.thunk grade ty) (law input) (Relation.expectation grade translate (law' image))
  rw [same input image environment]
  exact integrates_expectation grade translated (law' image)

/-- A score weights the unit continuation by its weight. -/
@[trust_claim] theorem related_score {context : Syntax.Core.Ctx}
    {weight : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Types.space (.real .nonneg))}
    {weight' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (.real .nonneg))}
    (related : Relation.Related (judgment := .val (.real .nonneg)) weight weight') :
    Relation.Related (judgment := .code .sfin .unit)
      (Hom.comp Meaning.Space.Primitive.scoreValue weight) (Relation.cpsScore weight') := by
  intro input image environment
  have equal : weight input = weight' image := related input image environment
  change Relation.IRel (.thunk .sfin .unit) (Meaning.Space.Primitive.scoreValue (weight input)) (Relation.cpsScore weight' image)
  rw [equal]
  exact integrates_score fun continuation => Relation.cpsScore_apply weight' image continuation

/-- Sequencing integrates the body's integral against the source, where the
body is related at every value of a measurable set of full source measure. The
continuation passed to the source integrates the body at each translated
value, and Fubini reads the composite as one integral. -/
@[trust_claim] theorem integrates_bind
    {parameter : QuasiBorel.Space Meaning.Space.Types.randomSource} {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade} {law : SFinite.Law (Meaning.Space.Types.space first)}
    {kernel : Hom (Meaning.Space.Types.space first)
      (SFinite.object (Meaning.Space.Types.space result))}
    {source' : Hom parameter (Meaning.Space.Types.space (Relation.integrator (.thunk left first)))}
    {body' : Hom (Space.product (Meaning.Space.Types.space (Relation.integrator first)) parameter)
      (Meaning.Space.Types.space (Relation.integrator (.thunk right result)))}
    (image : parameter.Carrier)
    (sourceRelated : Relation.Integrates (Relation.IRel first) law (source' image))
    {domain : Measure.Set (Meaning.Space.Types.space first).Carrier}
    (measurable : (Meaning.Space.Types.space first).toMeasurable.Measurable domain)
    (full : law.val (Measure.Set.complement domain) = Real.ENNReal.zero)
    (bodyRelated : ∀ value,
      domain value →
        ∀ translated,
          Relation.IRel first value translated →
            Relation.Integrates (Relation.IRel result) (kernel value) (body' (translated, image))) :
    Relation.Integrates (Relation.IRel result) (SFinite.bind law kernel)
      (Relation.cpsBind (left := left) (right := right) source' body' image) := by
  intro support supportMeasurable supportFull test continuation agree
  obtain ⟨keptMeasurable, keptFull⟩ :=
    SFinite.bind_null_kernel law kernel supportMeasurable supportFull
  have both : law.val (Measure.Set.complement (Measure.Set.inter
        (fun value => (kernel value).val (Measure.Set.complement support) = Real.ENNReal.zero)
        domain)) = Real.ENNReal.zero :=
    Measure.Measure.NullSet.mono (Measure.Measure.NullSet.union keptFull full) fun value outside =>
      Classical.byCases
        (fun kept : (kernel value).val (Measure.Set.complement support) = Real.ENNReal.zero =>
          Or.inr fun inside => outside ⟨kept, inside⟩)
        Or.inl
  rw [Relation.cpsBind_apply, ← SFinite.integral_apply, SFinite.integral_bind,
    SFinite.integral_apply]
  refine sourceRelated _
    ((Meaning.Space.Types.space first).toMeasurable.inter keptMeasurable measurable) both _ _
    fun value inside translated related => ?_
  change SFinite.mass _ (body' (translated, image) continuation) =
    SFinite.integral _ (test, kernel value)
  rw [SFinite.integral_apply]
  exact bodyRelated value inside.2 translated related support supportMeasurable inside.1 test
    continuation agree

/-- Sequencing integrates the body's integral against the source: the
continuation passed to the source integrates the body at each translated
value, and Fubini reads the composite as one integral. -/
@[trust_claim] theorem related_bind {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade}
    {source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Monad.laws left (Meaning.Space.Types.space first))}
    {body : Hom (Meaning.Space.Types.environment (first :: context))
      (Meaning.Space.Monad.laws right (Meaning.Space.Types.space result))}
    {source' : Hom (Meaning.Space.Types.environment (Relation.integratorContext context))
      (Meaning.Space.Types.space (Relation.integrator (.thunk left first)))}
    {body' : Hom (Meaning.Space.Types.environment (Relation.integratorContext (first :: context)))
      (Meaning.Space.Types.space (Relation.integrator (.thunk right result)))}
    (sourceRelated : Relation.Related (judgment := .code left first) source source')
    (bodyRelated : Relation.Related (judgment := .code right result) body body') :
    Relation.Related (judgment := .code (Syntax.Type.Grade.join left right) result)
      (Meaning.Space.Monad.Laws.sequence left right source body)
      (Relation.cpsBind source' body') := by
  intro input image environment
  change Relation.Integrates (Relation.IRel result) (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Meaning.Space.Types.space result)
    (Meaning.Space.Monad.Laws.sequence left right source body input)) (Relation.cpsBind source' body' image)
  rw [Meaning.Space.Monad.Laws.sequence_apply, Meaning.Space.Laws.embed_bind,
    Meaning.Space.Laws.embed_widenLeft]
  refine integrates_bind image (sourceRelated input image environment)
    (Meaning.Space.Types.space first).toMeasurable.univ (Relation.null_univ _)
    fun value _ translated related => ?_
  change Relation.Integrates (Relation.IRel result) (Meaning.Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Meaning.Space.Types.space result)
    (Meaning.Space.Monad.Laws.widenRight left right (Meaning.Space.Types.space result) (body (value, input)))) _
  rw [Meaning.Space.Laws.embed_widenRight]
  exact bodyRelated (value, input) (translated, image) ⟨related, environment⟩

end RePPL.Inference.Exact.Integration.Laws
