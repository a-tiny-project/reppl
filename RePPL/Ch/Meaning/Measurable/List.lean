module

public import RePPL.Ch.Meaning.Measurable.Pure
public import RePPL.Ch.Surface.Derived.List
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Semantics.ValueMeasurable
open Probability.Measure

/-- The empty list is a constant measurable value. -/
theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.listNil {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} (environment : Carrier.Space.FirstOrderContext context)
    (item : Syntax.FirstOrder element) :
    Meaning.Space.ValueMeasurable environment (.list item) .listNil
      (Surface.Derived.List.nilValue_pure item.total) :=
  Meaning.Space.ValueMeasurable.of_pure environment (.list item) _ _

theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.listCons {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {item : Syntax.FirstOrder element} {head : context ⊢ element} {tail : context ⊢ List element}
    {headPure : Syntax.Core.Pure head} {tailPure : Syntax.Core.Pure tail}
    (_headMeasurable : Meaning.Space.ValueMeasurable environment item head headPure)
    (_tailMeasurable : Meaning.Space.ValueMeasurable environment (.list item) tail tailPure) :
    Meaning.Space.ValueMeasurable environment (.list item) (.listCons head tail)
      (Surface.Derived.List.consValue_pure headPure tailPure) :=
  Meaning.Space.ValueMeasurable.of_pure environment (.list item) _ _

theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.listView {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {item : Syntax.FirstOrder element} {values : context ⊢ List element}
    {pure : Syntax.Core.Pure values}
    (_measurable : Meaning.Space.ValueMeasurable environment (.list item) values pure) :
    Meaning.Space.ValueMeasurable environment (.sum .unit (.product item (.list item)))
      (.listView values) (Surface.Derived.List.viewValue_pure pure) :=
  Meaning.Space.ValueMeasurable.of_pure environment (.sum .unit (.product item (.list item))) _ _

/-- The fold's only additional premise is joint measurability of its actual
step value applied to an element, recursive result, and captured environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.listFold
    {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {item : Syntax.FirstOrder element}
    {output : Syntax.FirstOrder result} {step : context ⊢ element → result → result}
    {initial : context ⊢ result} {values : context ⊢ List element}
    {stepPure : Syntax.Core.Pure step} {initialPure : Syntax.Core.Pure initial}
    {valuesPure : Syntax.Core.Pure values}
    (_stepMeasurable : MeasurableMap
      (Space.product item.space (Space.product output.space environment.space)) output.space
      (fun input => step.eval Carrier.Base.base stepPure input.2.2 input.1 input.2.1))
    (_initialMeasurable : Meaning.Space.ValueMeasurable environment output initial initialPure)
    (_valuesMeasurable : Meaning.Space.ValueMeasurable environment (.list item) values valuesPure) :
    Meaning.Space.ValueMeasurable environment output (.listFold step initial values)
      (Surface.Derived.List.foldValue_pure stepPure initialPure valuesPure) :=
  Meaning.Space.ValueMeasurable.of_pure environment output _ _

theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.listFold_lam_pure {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty} {body : Syntax.Core.Val (result :: element :: context) result}
    {initial : context ⊢ result} {values : context ⊢ List element}
    (item : Syntax.FirstOrder element) (output : Syntax.FirstOrder result)
    (bodyPure : Syntax.Core.Pure body) (initialPure : Syntax.Core.Pure initial)
    (valuesPure : Syntax.Core.Pure values) :
    Syntax.Core.Pure (Syntax.Core.Phrase.listFold (.lam (.lam body)) initial values) :=
  Surface.Derived.List.foldValue_pure
    (Bool.and_eq_true_iff.mpr ⟨item.total,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨output.total, output.total⟩,
        Bool.and_eq_true_iff.mpr
          ⟨output.total, Bool.and_eq_true_iff.mpr ⟨output.total, bodyPure⟩⟩⟩⟩)
    initialPure valuesPure

/-- A fold whose step is two literal abstractions is measurable when the
step's body is, at the environment extended by the element and then the
recursive result. It is `listFold` at the body's evaluation. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.listFold_lam
    {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {item : Syntax.FirstOrder element}
    {output : Syntax.FirstOrder result}
    {body : Syntax.Core.Val (result :: element :: context) result} {initial : context ⊢ result}
    {values : context ⊢ List element} {bodyPure : Syntax.Core.Pure body}
    {initialPure : Syntax.Core.Pure initial} {valuesPure : Syntax.Core.Pure values}
    (_bodyMeasurable : Meaning.Space.ValueMeasurable
      (Carrier.Space.FirstOrderContext.cons output
        (Carrier.Space.FirstOrderContext.cons item environment))
      output body bodyPure)
    (_initialMeasurable : Meaning.Space.ValueMeasurable environment output initial initialPure)
    (_valuesMeasurable : Meaning.Space.ValueMeasurable environment (.list item) values valuesPure) :
    Meaning.Space.ValueMeasurable environment output (.listFold (.lam (.lam body)) initial values)
      (Meaning.Space.ValueMeasurable.listFold_lam_pure item output bodyPure initialPure
        valuesPure) :=
  Meaning.Space.ValueMeasurable.of_pure environment output _ _

end RePPL.Ch.Semantics.ValueMeasurable
