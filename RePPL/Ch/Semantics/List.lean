import RePPL.Ch.Semantics.Types
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics.ValueMeasurable
open Problib.Measure

/-- The empty list is a constant measurable value. -/
theorem listNil {context : Ctx} {element : Ty} (environment : FirstOrderContext context)
    (item : FirstOrder element) :
    ValueMeasurable environment (.list item) .listNil item.total :=
  MeasurableMap.constant _ _ []

theorem listCons {context : Ctx} {element : Ty} {environment : FirstOrderContext context}
    {item : FirstOrder element} {head : context ⊢ element} {tail : context ⊢ List element}
    {headPure : Pure head} {tailPure : Pure tail}
    (headMeasurable : ValueMeasurable environment item head headPure)
    (tailMeasurable : ValueMeasurable environment (.list item) tail tailPure) :
    ValueMeasurable environment (.list item) (.listCons head tail)
      (Bool.and_eq_true_iff.mpr ⟨headPure, tailPure⟩) :=
  MeasurableMap.comp (ListSpace.cons_measurable item.space)
    (Space.pair_measurable headMeasurable tailMeasurable)

theorem listView {context : Ctx} {element : Ty} {environment : FirstOrderContext context}
    {item : FirstOrder element} {values : context ⊢ List element} {pure : Pure values}
    (measurable : ValueMeasurable environment (.list item) values pure) :
    ValueMeasurable environment (.sum .unit (.product item (.list item))) (.listView values) pure := by
  have equal : (Val.listView values).eval base pure =
      (fun input => ListSpace.view (values.eval base pure input)) := by
    funext input
    simp only [Phrase.eval]
    cases values.eval base pure input <;> rfl
  unfold ValueMeasurable
  rw [equal]
  exact fun {set} => MeasurableMap.comp (ListSpace.view_measurable item.space) measurable

/-- The fold's only additional premise is joint measurability of its actual
step value applied to an element, recursive result, and captured environment. -/
@[trust_claim] theorem listFold {context : Ctx} {element result : Ty} {environment : FirstOrderContext context}
    {item : FirstOrder element} {output : FirstOrder result}
    {step : context ⊢ element → result → result}
    {initial : context ⊢ result} {values : context ⊢ List element}
    {stepPure : Pure step} {initialPure : Pure initial} {valuesPure : Pure values}
    (stepMeasurable : MeasurableMap (Space.product item.space
      (Space.product output.space environment.space)) output.space
      (fun input => step.eval base stepPure input.2.2 input.1 input.2.1))
    (initialMeasurable : ValueMeasurable environment output initial initialPure)
    (valuesMeasurable : ValueMeasurable environment (.list item) values valuesPure) :
    ValueMeasurable environment output (.listFold step initial values)
      (Bool.and_eq_true_iff.mpr ⟨stepPure, Bool.and_eq_true_iff.mpr ⟨initialPure, valuesPure⟩⟩) :=
  MeasurableMap.comp (ListSpace.fold_measurable initialMeasurable stepMeasurable)
    (Space.pair_measurable valuesMeasurable (MeasurableMap.identity environment.space))

private theorem listFold_lam_pure {context : Ctx} {element result : Ty}
    {body : Val (result :: element :: context) result}
    {initial : context ⊢ result} {values : context ⊢ List element}
    (item : FirstOrder element) (output : FirstOrder result)
    (bodyPure : Pure body) (initialPure : Pure initial) (valuesPure : Pure values) :
    Pure (Phrase.listFold (.lam (.lam body)) initial values) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨item.total, Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨output.total, output.total⟩, Bool.and_eq_true_iff.mpr
        ⟨output.total, Bool.and_eq_true_iff.mpr ⟨output.total, bodyPure⟩⟩⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨initialPure, valuesPure⟩⟩

/-- A fold whose step is two literal abstractions is measurable when the
step's body is, at the environment extended by the element and then the
recursive result. It is `listFold` at the body's evaluation. -/
@[trust_claim] theorem listFold_lam {context : Ctx} {element result : Ty}
    {environment : FirstOrderContext context}
    {item : FirstOrder element} {output : FirstOrder result}
    {body : Val (result :: element :: context) result}
    {initial : context ⊢ result} {values : context ⊢ List element}
    {bodyPure : Pure body} {initialPure : Pure initial} {valuesPure : Pure values}
    (bodyMeasurable : ValueMeasurable
      (FirstOrderContext.cons output (FirstOrderContext.cons item environment)) output
      body bodyPure)
    (initialMeasurable : ValueMeasurable environment output initial initialPure)
    (valuesMeasurable : ValueMeasurable environment (.list item) values valuesPure) :
    ValueMeasurable environment output (.listFold (.lam (.lam body)) initial values)
      (listFold_lam_pure item output bodyPure initialPure valuesPure) := by
  apply listFold (item := item) (stepPure := Pure.left
    (listFold_lam_pure item output bodyPure initialPure valuesPure))
  · exact MeasurableMap.comp bodyMeasurable
      (Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
        (Space.pair_measurable (Space.first_measurable _ _)
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
  · exact initialMeasurable
  · exact valuesMeasurable

end RePPL.Ch.Semantics.ValueMeasurable
